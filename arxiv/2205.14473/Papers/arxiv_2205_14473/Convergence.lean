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

public import Papers.arxiv_2205_14473.DescentBounds

/-!
# Efficient-Adam: Iteration Complexity and Convergence Theorems (`arXiv:2205.14473v1`)

Main convergence rates and iteration complexity bounds for distributed Efficient-Adam with two-way
quantization, two-way compression, and zero-clamped logarithmic quantization in Congliang Chen,
Li Shen, Wei Liu, and Zhi-Quan Luo, *"Efficient-Adam: Communication-Efficient Distributed Adam"*
(`arXiv:2205.14473v1`).

## Main declarations

- **Telescoping virtual-iterate descent**: `expected_F_adamVirtualHat_sub_le_of_quant`,
  `expected_F_adamVirtualHat_sub_le`.
- **Finite-horizon convergence rate**: `expected_grad_norm_sq_rate_of_quant`,
  `expected_grad_norm_sq_rate`.
- **Iteration complexity under two-way quantization**: `complexity_quantization_of_quant`,
  `complexity_quantization`, `complexity_quantization_stationary_of_quant`,
  `complexity_quantization_stationary`.
- **Iteration complexity under bi-directional compressors**: `compressor_complexity`.
- **Iteration and encoding complexity for logarithmic quantization**:
  `logFloorQuantizer_complexity`, `logFloorQuantizer_trajectory_in_box`,
  `repaired_bit_complexity_quantization`, `adamRepairedC5`, `logFloorUpperExp`,
  `logFloorLowerExp`, `exists_logFloor_exponents`, and `bit_complexity_quantization`.

## Source correspondence

- `texfiles/efficient_Adam.tex`: Theorem 1 (`complexity-quantization`), Repaired Corollary 1
  (`bit-complexity-quantization`), and Corollary 2 (`compressor-complexity`).
- `texfiles/supplementary_proof.tex`: Appendix A proof of Theorem 1.

## Formalization Notes

See `Papers/arxiv_2205_14473/Errata.lean` regarding the `(2 - δ_s)` quantizer bias factor
inherited from Lemma 7 and the clamping/bounding repairs to the logarithmic quantizer
complexity corollary.
-/

public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Telescoping Virtual-Iterate Descent -/

/-- Telescoping expected objective descent for the combined virtual iterate over horizon `T`
under trajectory-restricted two-way quantization conditions:
`F* - F(x₁) ≤ ∑_{t=0}^{T-1} M_t`. -/
theorem expected_F_adamVirtualHat_sub_le_of_quant {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ k < T, ∀ i, Measurable (g k i))
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ l < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' l)
    (hQw_err : ∀ l < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' l i)
    (hQw_norm : ∀ l < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w l i) :
    F_star - F x₁ ≤
      ∑ t ∈ Finset.range T,
        adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t := by
  let gT : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k i ω ↦ truncGrad T (fun m i' ↦ g m i' ω) k i
  have hgT_meas : ∀ k, ∀ i, Measurable (gT k i) := fun k i ↦ by
    by_cases hk : k < T
    · convert hg_meas k hk i using 2 with ω; simp [gT, hk]
    · convert (measurable_const :
          Measurable (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))))
        using 2 with ω; simp [gT, hk]
  have hrun_eq : ∀ s ≤ T, ∀ ω,
      efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) s =
        efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s :=
    fun s hs ω ↦ efficientAdamRun_truncGrad_eq x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s hs
  have hΔ_eq : ∀ t < T, ∀ ω,
      adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t =
        adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t := fun t ht ω ↦ by
    ext i j; simp only [adamDelta_apply, hrun_eq (t + 1) ht ω]
  have hsavg_eq : ∀ t < T, ∀ ω,
      adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t =
        adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t := fun t ht ω ↦ by
    simp only [adamServerAvg_def, adamWorkerDelta_def, hΔ_eq t ht ω, hrun_eq t ht.le ω]
  have hhat_eq : ∀ s ≤ T, ∀ ω,
      adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) s =
        adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s := fun s hs ω ↦ by
    simp only [adamVirtualHat_def, adamVirtualTilde_def, adamAvgWorkerError_def, hrun_eq s hs ω]
  have hQs_err_T : ∀ l < T, ∀ ω,
      QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_s δ_s' l := fun l hl ω ↦ by
    rw [QsErrAt_def]
    simpa only [QsErrAt_def, hsavg_eq l hl ω, hrun_eq l hl.le ω] using hQs_err l hl ω
  have hQw_err_T : ∀ l < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_w δ_w' l i := fun l hl i ω ↦ by
    rw [QwErrAt_def]
    simpa only [QwErrAt_def, hΔ_eq l hl ω, hrun_eq l hl.le ω] using hQw_err l hl i ω
  have hQw_norm_T : ∀ l < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) δ_w l i := fun l hl i ω ↦ by
    rw [QwNormAt_def]
    simpa only [QwNormAt_def, hΔ_eq l hl ω, hrun_eq l hl.le ω] using hQw_norm l hl i ω
  let f : ℕ → ℝ := fun t ↦
    ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t) ∂volume
  have hf_int : ∀ s ≤ T,
      Integrable (fun ω ↦ F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s))
        volume := fun s hs ↦ by
    have h1 := integrable_F_adamVirtualHat F x₁ α β θ eps T gT
      hF_diff hT hβ0 hβ1 hθ0 heps hγ hQs_meas hQw_meas s (fun k _ ↦ hgT_meas k)
    exact h1.congr (ae_of_all volume fun ω ↦ congrArg F (hhat_eq s hs ω))
  have hf_0 : f 0 = F x₁ := by
    simp only [f, adamVirtualHat_zero, integral_const, probReal_univ, one_smul]
  have hf_T : F_star ≤ f T := by
    calc
      F_star = ∫ _ : Ω, F_star ∂volume := by simp [probReal_univ]
      _ ≤ f T :=
        integral_mono_ae (integrable_const F_star) (hf_int T le_rfl)
          (ae_of_all volume fun ω ↦ hF_lb _)
  have htele_aux : ∀ n : ℕ, f n - f 0 = ∑ t ∈ Finset.range n, (f (t + 1) - f t) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have htele := htele_aux T
  have hstep : ∑ t ∈ Finset.range T, (f (t + 1) - f t) ≤
      ∑ t ∈ Finset.range T, adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hdesc_T := expected_virtualHat_descent_le_of_quant F x₁ α β θ eps L T Q_s Q_w gT t ht_lt
      hF_diff hL hF_lip hT hβ0 hβ1 hθ0 heps hγ hQs_meas hQw_meas (fun k _ ↦ hgT_meas k)
      hδs0 hδs1 hδs' hδw0 hδw1 hδw'
      (fun l hl ω ↦ hQs_err_T l (lt_trans hl ht_lt) ω)
      (fun l hl i ω ↦ hQw_err_T l (lt_trans hl ht_lt) i ω)
      (fun l hl i ω ↦ hQw_norm_T l (lt_trans hl ht_lt) i ω)
    have h_fsucc :
        ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) (t + 1)) ∂volume =
          f (t + 1) :=
      integral_congr_ae (ae_of_all volume fun ω ↦ congrArg F (hhat_eq (t + 1) ht_lt ω))
    have h_fcurr :
        ∫ ω, F (adamVirtualHat x₁ α β θ eps T Q_s Q_w (fun k i' ↦ gT k i' ω) t) ∂volume =
          f t :=
      integral_congr_ae (ae_of_all volume fun ω ↦ congrArg F (hhat_eq t ht_lt.le ω))
    have h_mt :
        adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w gT t =
          adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t := by
      rw [adamNotationMt_def, adamNotationMt_def]
      exact integral_congr_ae (ae_of_all volume fun ω ↦ by
        simp only [hrun_eq t ht_lt.le ω, adamDeltaBar_def, hΔ_eq t ht_lt ω])
    rw [h_fsucc, h_fcurr, h_mt] at hdesc_T
    linarith
  linarith

/-- Telescoping expected objective descent for the combined virtual iterate over horizon `T`
under global two-way quantization maps. -/
theorem expected_F_adamVirtualHat_sub_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ} [NeZero d]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ k < T, ∀ i, Measurable (g k i))
    (hQs : IsQuantizationMap Q_s δ_s δ_s')
    (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    F_star - F x₁ ≤
      ∑ t ∈ Finset.range T,
        adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t :=
  expected_F_adamVirtualHat_sub_le_of_quant F x₁ α β θ eps L F_star T Q_s Q_w g
    hF_diff hF_lb hL hF_lip hT hβ0 hβ1 hθ0 heps hγ hQs_meas hQw_meas hg_meas
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))

/-! ### Finite-Horizon Convergence Rate and Iteration Complexity -/

/-- Explicit finite-horizon expected squared gradient norm bound for Efficient-Adam under
trajectory-restricted two-way quantization conditions. -/
theorem expected_grad_norm_sq_rate_of_quant {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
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
    (hQs_err : ∀ t < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' t)
    (hQs_norm : ∀ t < T, ∀ ω, QsNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s t)
    (hQw_err : ∀ t < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' t i)
    (hQw_norm : ∀ t < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w t i) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * Real.sqrt T) *
        (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) +
      (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
        (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
          (1 - β)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hg_m : ∀ k < T, ∀ i, Measurable (g k i) := fun k hk i ↦
    (hg_meas k hk i).measurable.mono (ℱ.le (k + 1)) le_rfl
  have htele := expected_F_adamVirtualHat_sub_le_of_quant F x₁ α β θ eps L F_star T Q_s Q_w g
    hF_diff hF_lb hL hF_lip hT hβ0 hβ1 hθ0 heps.le hγ hQs_meas hQw_meas hg_m
    hδs0 hδs1 hδs' hδw0 hδw1 hδw' hQs_err hQw_err hQw_norm
  have hdrift := sum_adamNotationMt_le_of_quant ℱ F x₁ α β θ eps L T Q_s Q_w g
    hL hF_lip hT hα.le hβ0 hβ1 hθ0 hθ1 heps hγ hG hQs_meas hQw_meas
    hg_meas hg_bound hg_unbiased hδs0 hδs1 hδs' hδw0 hδw1 hδw'
    hQs_err hQs_norm hQw_err hQw_norm
  have hunif := expected_grad_norm_sq_uniform_le_of_quant ℱ F x₁ α β θ eps L T Q_s Q_w g
    hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hQs_meas hQw_meas hg_meas hg_bound
    hδs0 hδs1 hδs' hδw0 hδw1 hδw' hQs_err hQw_err hQw_norm
  set S_w : ℝ := ∑ t ∈ Finset.range T, ∑ i : Fin N,
    ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
      (gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x) ∂volume
  set C_2 : ℝ := adamC2 d α β θ eps L G δ_s δ_w T
  set C_3 : ℝ := adamC3 d β θ eps G T
  set E_q : ℝ := δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)
  have hSw_le : ((1 - β) / (2 * (N : ℝ))) * S_w ≤
      (F x₁ - F_star + C_2) + L * (2 - δ_s) * C_3 * α * Real.sqrt T * E_q := by
    linarith
  let M_scale : ℝ := (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * Real.sqrt T)
  have hM_nn : 0 ≤ M_scale := by positivity
  have h_unif_rew :
      Real.sqrt (G ^ 2 + eps * (d : ℝ)) / (α * Real.sqrt T * (N : ℝ)) * S_w =
        M_scale * (((1 - β) / (2 * (N : ℝ))) * S_w) := by
    dsimp only [M_scale]
    field_simp [h1mβ_pos.ne', hα.ne', hsqT_pos.ne', hN_pos.ne']
  have h_err_rew :
      M_scale * (L * (2 - δ_s) * C_3 * α * Real.sqrt T * E_q) =
        E_q * (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * C_3 / (1 - β)) := by
    dsimp only [M_scale]
    field_simp [h1mβ_pos.ne', hα.ne', hsqT_pos.ne']
  calc
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume
        ≤ Real.sqrt (G ^ 2 + eps * (d : ℝ)) / (α * Real.sqrt T * (N : ℝ)) * S_w := hunif
    _ = M_scale * (((1 - β) / (2 * (N : ℝ))) * S_w) := h_unif_rew
    _ ≤ M_scale * ((F x₁ - F_star + C_2) + L * (2 - δ_s) * C_3 * α * Real.sqrt T * E_q) :=
          mul_le_mul_of_nonneg_left hSw_le hM_nn
    _ = M_scale * (F x₁ - F_star + C_2) +
          E_q * (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * C_3 / (1 - β)) := by
          rw [mul_add, h_err_rew]

/-- Explicit finite-horizon expected squared gradient norm bound for Efficient-Adam under global
two-way quantization maps. -/
theorem expected_grad_norm_sq_rate {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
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
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * Real.sqrt T) *
        (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) +
      (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
        (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
          (1 - β)) :=
  expected_grad_norm_sq_rate_of_quant ℱ F x₁ α β θ eps L F_star T Q_s Q_w g
    hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hQs_meas hQw_meas
    hg_meas hg_bound hg_unbiased
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ ↦ hQs.2.2.2 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))

private lemma first_term_le_of_iter_bound {G eps α β varepsilon ΔF C₂ : ℝ} {d T : ℕ}
    (hT_pos : (0 : ℝ) < T) (hα : 0 < α) (h1mβ_pos : 0 < 1 - β)
    (heps : 0 < eps) (hvar_pos : 0 < varepsilon)
    (hΔF : 0 ≤ ΔF) (hC₂ : 0 ≤ C₂)
    (hT_ge : 4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (ΔF + C₂) ^ 2 ≤ (T : ℝ)) :
    (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * Real.sqrt T) * (ΔF + C₂) ≤
      varepsilon := by
  have hGe_nn : 0 ≤ G ^ 2 + eps * (d : ℝ) := by positivity
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  let q : ℝ :=
    (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * varepsilon) * (ΔF + C₂)
  have hq_nn : 0 ≤ q := by positivity
  have hq_sq : q ^ 2 =
      4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) * (ΔF + C₂) ^ 2 := by
    dsimp only [q]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hGe_nn]
    ring
  have hq_le_sqT : q ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq hq_nn]
    exact Real.sqrt_le_sqrt (hq_sq ▸ hT_ge)
  have h_eq :
      (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * Real.sqrt T) * (ΔF + C₂) =
        q * (varepsilon / Real.sqrt T) := by
    dsimp only [q]
    field_simp [h1mβ_pos.ne', hα.ne', hvar_pos.ne', hsqT_pos.ne']
  calc
    (2 * Real.sqrt (G ^ 2 + eps * (d : ℝ))) / ((1 - β) * α * Real.sqrt T) * (ΔF + C₂)
        = q * (varepsilon / Real.sqrt T) := h_eq
    _ ≤ Real.sqrt T * (varepsilon / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right hq_le_sqT (div_nonneg hvar_pos.le hsqT_pos.le)
    _ = varepsilon := mul_div_cancel₀ varepsilon hsqT_pos.ne'

/-- Iteration complexity of Efficient-Adam under trajectory-restricted two-way quantization:
whenever `T ≥ 4 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₂)^2`,
the uniform-pick expected squared gradient norm satisfies
`(1 / T) ∑_{t=0}^{T-1} 𝔼[‖∇F(x_t)‖^2] ≤ varepsilon + (δ_s' / δ_s + (2 - δ_w) δ_w' / (δ_s δ_w)) *
(2 L (2 - δ_s) √(G^2 + ε d) C₃ / (1 - β))`. -/
theorem complexity_quantization_of_quant {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ t < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' t)
    (hQs_norm : ∀ t < T, ∀ ω, QsNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s t)
    (hQw_err : ∀ t < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' t i)
    (hQw_norm : ∀ t < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w t i)
    (hT_ge : 4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon +
        (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
          (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
            (1 - β)) := by
  have hrate := expected_grad_norm_sq_rate_of_quant ℱ F x₁ α β θ eps L F_star T Q_s Q_w g
    hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hQs_meas hQw_meas
    hg_meas hg_bound hg_unbiased hδs0 hδs1 hδs' hδw0 hδw1 hδw'
    hQs_err hQs_norm hQw_err hQw_norm
  have hC₂_nn : 0 ≤ adamC2 d α β θ eps L G δ_s δ_w T :=
    (adam_constants_nonneg hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hL hG
      hδs0 (by linarith) hδw0 (by linarith)).2.1
  have h1 := first_term_le_of_iter_bound (Nat.cast_pos.mpr hT) hα (sub_pos.mpr hβ1)
    heps hvar_pos (sub_nonneg.mpr (hF_lb x₁)) hC₂_nn hT_ge
  linarith

/-- Main iteration complexity theorem of Efficient-Adam under global two-way quantization:
whenever `T ≥ 4 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₂)^2`,
the uniform-pick expected squared gradient norm satisfies
`(1 / T) ∑_{t=0}^{T-1} 𝔼[‖∇F(x_t)‖^2] ≤ varepsilon + (δ_s' / δ_s + (2 - δ_w) δ_w' / (δ_s δ_w)) *
(2 L (2 - δ_s) √(G^2 + ε d) C₃ / (1 - β))`. -/
theorem complexity_quantization {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hQs : IsQuantizationMap Q_s δ_s δ_s')
    (hQw : IsQuantizationMap Q_w δ_w δ_w')
    (hT_ge : 4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon +
        (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
          (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
            (1 - β)) :=
  complexity_quantization_of_quant ℱ F x₁ α β θ eps L F_star varepsilon T Q_s Q_w g
    hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hQs_meas hQw_meas hg_meas hg_bound hg_unbiased
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ ↦ hQs.2.2.2 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))
    hT_ge

/-- Pointwise `varepsilon`-stationary predicate: `F` is differentiable at `x` and
`‖gradient F x‖^2 ≤ varepsilon`. -/
@[expose] def IsEpsStationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (varepsilon : ℝ) (x : E) : Prop :=
  DifferentiableAt ℝ F x ∧ ‖gradient F x‖ ^ 2 ≤ varepsilon

@[grind =]
theorem isEpsStationary_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (varepsilon : ℝ) (x : E) :
    IsEpsStationary F varepsilon x ↔
      DifferentiableAt ℝ F x ∧ ‖gradient F x‖ ^ 2 ≤ varepsilon :=
  Iff.rfl

private lemma iter_bound_half_of_sixteen {G eps α β varepsilon ΔF : ℝ} {d T : ℕ}
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      ΔF ^ 2 ≤ (T : ℝ)) :
    4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * (varepsilon / 2) ^ 2) *
      ΔF ^ 2 ≤ (T : ℝ) := by
  have h1 :
      4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * (varepsilon / 2) ^ 2) =
        16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) := by
    field_simp
    ring
  rw [h1]
  exact hT_ge

/-- Exact `varepsilon`-stationary point guarantee under trajectory-restricted two-way quantization
when the additive quantization error budget is at most `varepsilon / 2` and
`T ≥ 16 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₂)^2`. -/
theorem complexity_quantization_stationary_of_quant {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ t < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' t)
    (hQs_norm : ∀ t < T, ∀ ω, QsNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s t)
    (hQw_err : ∀ t < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' t i)
    (hQw_norm : ∀ t < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w t i)
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ))
    (herr_half :
      (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
        (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
          (1 - β)) ≤ varepsilon / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon := by
  have h_bound := complexity_quantization_of_quant ℱ F x₁ α β θ eps L F_star (varepsilon / 2)
    T Q_s Q_w g hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG
    (half_pos hvar_pos) hQs_meas hQw_meas hg_meas hg_bound hg_unbiased
    hδs0 hδs1 hδs' hδw0 hδw1 hδw' hQs_err hQs_norm hQw_err hQw_norm
    (iter_bound_half_of_sixteen hT_ge)
  linarith

/-- Exact `varepsilon`-stationary point guarantee under global two-way quantization when the
additive quantization error budget is at most `varepsilon / 2` and
`T ≥ 16 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₂)^2`. -/
theorem complexity_quantization_stationary {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hQs : IsQuantizationMap Q_s δ_s δ_s')
    (hQw : IsQuantizationMap Q_w δ_w δ_w')
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ))
    (herr_half :
      (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
        (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
          (1 - β)) ≤ varepsilon / 2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon := by
  have h_bound := complexity_quantization ℱ F x₁ α β θ eps L F_star (varepsilon / 2)
    T Q_s Q_w g hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG
    (half_pos hvar_pos) hQs_meas hQw_meas hg_meas hg_bound hg_unbiased hQs hQw
    (iter_bound_half_of_sixteen hT_ge)
  linarith

/-- Iteration complexity of Efficient-Adam under bi-directional compressors: when `Q_s` and `Q_w`
satisfy the compressor contraction property (`δ_s' = δ_w' = 0`), the uniform-pick expected squared
gradient norm reaches `≤ varepsilon` with zero additive error whenever
`T ≥ 4 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₂)^2`. -/
theorem compressor_complexity {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero d] [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_w : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
    (hQs : IsCompressorMap Q_s δ_s)
    (hQw : IsCompressorMap Q_w δ_w)
    (hT_ge : 4 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC2 d α β θ eps L G δ_s δ_w T) ^ 2 ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon := by
  have h1 := complexity_quantization ℱ F x₁ α β θ eps L F_star varepsilon T Q_s Q_w g
    hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hQs_meas hQw_meas hg_meas hg_bound hg_unbiased
    hQs.isQuantizationMap hQw.isQuantizationMap hT_ge
  have hz :
      ((0 : ℝ) / δ_s + (2 - δ_w) * 0 / (δ_s * δ_w)) *
        (2 * L * (2 - δ_s) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
          (1 - β)) = 0 := by
    simp
  linarith

/-- Bit and iteration complexity of Efficient-Adam under zero-clamped logarithmic quantization:
for `Q = logFloorQuantizer k K` (`k < K`), whenever all quantizer inputs along the `T`-step
trajectory lie in the coordinatewise `ℓ_∞` box `{u | ∀ j, |u_j| ≤ 2^K + 2^(K - 1)}`, `Q`
satisfies `IsQuantizationMapOn Q box (1/2) (2^k √d)`, achieving expected squared gradient norm
`≤ varepsilon` once `T ≥ 16 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₄)^2`
and `2^k * (24 L √d √(G^2 + ε d) C₃ / (1 - β)) ≤ varepsilon / 2`, while encoding each
coordinate in `2 * (K - k).toNat + 3` codewords. -/
theorem logFloorQuantizer_complexity {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (k K : ℤ) (hkK : k < K)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T
            (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t).x)
    (hs_box : ∀ t < T, ∀ ω, ∀ j : Fin d,
      |(adamServerAvg x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t +
        (efficientAdamRun x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t).eServer) j| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1))
    (hw_box : ∀ t < T, ∀ i : Fin N, ∀ ω, ∀ j : Fin d,
      |(-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t i +
        (efficientAdamRun x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t).eWorker i) j| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1))
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC4 d α β θ eps L G T) ^ 2 ≤ (T : ℝ))
    (hk_ge : (2 : ℝ) ^ k *
      (24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
        (1 - β)) ≤ varepsilon / 2) :
    Fintype.card (LogFloorCode k K) = 2 * (K - k).toNat + 3 ∧
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T
          (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon := by
  refine ⟨card_logFloorCode k K, ?_⟩
  let Q := logFloorQuantizer (d := d) k K
  have hQ_meas : Measurable Q := measurable_logFloorQuantizer k K
  have hQ_box := logFloorQuantizer_isQuantizationMapOn_box (d := d) hkK
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hδ'_nn : 0 ≤ (2 : ℝ) ^ k * Real.sqrt d := by positivity
  have hQs_err : ∀ t < T, ∀ ω,
      QsErrAt x₁ α β θ eps T Q Q (fun m i' ↦ g m i' ω) (1 / 2) ((2 : ℝ) ^ k * Real.sqrt d) t :=
    fun t ht ω ↦ by
      rw [QsErrAt_def]
      exact hQ_box.2.2.1 _ (hs_box t ht ω)
  have hQs_norm : ∀ t < T, ∀ ω,
      QsNormAt x₁ α β θ eps T Q Q (fun m i' ↦ g m i' ω) (1 / 2) t := fun t ht ω ↦ by
    rw [QsNormAt_def]
    exact hQ_box.2.2.2 _ (hs_box t ht ω)
  have hQw_err : ∀ t < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q Q (fun m i' ↦ g m i' ω) (1 / 2) ((2 : ℝ) ^ k * Real.sqrt d) t i :=
    fun t ht i ω ↦ by
      rw [QwErrAt_def]
      exact hQ_box.2.2.1 _ (hw_box t ht i ω)
  have hQw_norm : ∀ t < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q Q (fun m i' ↦ g m i' ω) (1 / 2) t i := fun t ht i ω ↦ by
    rw [QwNormAt_def]
    exact hQ_box.2.2.2 _ (hw_box t ht i ω)
  have hT_c2 :
      16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
        (F x₁ - F_star + adamC2 d α β θ eps L G (1 / 2) (1 / 2) T) ^ 2 ≤ (T : ℝ) := by
    rw [adamC2_half_eq_adamC4]; exact hT_ge
  have herr_half :
      (((2 : ℝ) ^ k * Real.sqrt d) / (1 / 2) +
          (2 - (1 / 2 : ℝ)) * ((2 : ℝ) ^ k * Real.sqrt d) / ((1 / 2 : ℝ) * (1 / 2))) *
        (2 * L * (2 - (1 / 2 : ℝ)) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
          adamC3 d β θ eps G T / (1 - β)) ≤ varepsilon / 2 := by
    have heq :
        (((2 : ℝ) ^ k * Real.sqrt d) / (1 / 2) +
            (2 - (1 / 2 : ℝ)) * ((2 : ℝ) ^ k * Real.sqrt d) / ((1 / 2 : ℝ) * (1 / 2))) *
          (2 * L * (2 - (1 / 2 : ℝ)) * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
            adamC3 d β θ eps G T / (1 - β)) =
          (2 : ℝ) ^ k * (24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
            adamC3 d β θ eps G T / (1 - β)) := by ring
    exact heq.trans_le hk_ge
  exact complexity_quantization_stationary_of_quant ℱ F x₁ α β θ eps L F_star varepsilon T Q Q g
    hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hQ_meas hQ_meas hg_meas hg_bound hg_unbiased
    hhalf_pos hhalf_le hδ'_nn hhalf_pos hhalf_le hδ'_nn
    hQs_err hQs_norm hQw_err hQw_norm hT_c2 herr_half

private lemma logFloor_adamServerAvg_abs_le {d N : ℕ} [NeZero N]
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (k K : ℤ) (hkK : k < K) (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (j : Fin d) :
    |adamServerAvg x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s j| ≤
      (2 : ℝ) ^ K := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have heq :
      adamServerAvg x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s j =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          logFloorScalar k K
            ((-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s i +
              (efficientAdamRun x₁ α β θ eps T
                (logFloorQuantizer k K) (logFloorQuantizer k K) g s).eWorker i) j) := by
    rw [adamServerAvg_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [adamWorkerDelta_def, logFloorQuantizer_apply]
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  have hsum_le :
      |∑ i : Fin N, logFloorScalar k K
          ((-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s i +
            (efficientAdamRun x₁ α β θ eps T
              (logFloorQuantizer k K) (logFloorQuantizer k K) g s).eWorker i) j)| ≤
        (N : ℝ) * (2 : ℝ) ^ K := by
    calc |∑ i : Fin N, logFloorScalar k K
            ((-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s i +
              (efficientAdamRun x₁ α β θ eps T
                (logFloorQuantizer k K) (logFloorQuantizer k K) g s).eWorker i) j)|
        ≤ ∑ i : Fin N, |logFloorScalar k K
            ((-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s i +
              (efficientAdamRun x₁ α β θ eps T
                (logFloorQuantizer k K) (logFloorQuantizer k K) g s).eWorker i) j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (2 : ℝ) ^ K :=
          Finset.sum_le_sum fun i _ ↦ abs_logFloorScalar_le_two_pow hkK.le _
      _ = (N : ℝ) * (2 : ℝ) ^ K := by simp
  calc (N : ℝ)⁻¹ *
        |∑ i : Fin N, logFloorScalar k K
          ((-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g s i +
            (efficientAdamRun x₁ α β θ eps T
              (logFloorQuantizer k K) (logFloorQuantizer k K) g s).eWorker i) j)|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
    _ = (2 : ℝ) ^ K := by field_simp [hN_pos.ne']

/-- Inductive coordinatewise box invariance for `logFloorQuantizer k K` (`k < K`): whenever
`α / √((1 - γ) θ) ≤ 2^K`, both worker and server error accumulators remain bounded by `2^(K - 1)`
and all quantizer inputs stay within `[-(2^K + 2^(K - 1)), 2^K + 2^(K - 1)]` at every step `t`. -/
theorem logFloorQuantizer_trajectory_in_box {d N : ℕ} [NeZero N]
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (k K : ℤ) (hkK : k < K)
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hK_ge : α / Real.sqrt ((1 - adamGamma β θ T) * θ) ≤ (2 : ℝ) ^ K) (t : ℕ) :
    (∀ i : Fin N, ∀ j : Fin d,
      |(efficientAdamRun x₁ α β θ eps T
          (logFloorQuantizer k K) (logFloorQuantizer k K) g t).eWorker i j| ≤
        (2 : ℝ) ^ (K - 1)) ∧
    (∀ j : Fin d,
      |(efficientAdamRun x₁ α β θ eps T
          (logFloorQuantizer k K) (logFloorQuantizer k K) g t).eServer j| ≤
        (2 : ℝ) ^ (K - 1)) ∧
    (∀ i : Fin N, ∀ j : Fin d,
      |(-adamDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g t i +
          (efficientAdamRun x₁ α β θ eps T
            (logFloorQuantizer k K) (logFloorQuantizer k K) g t).eWorker i) j| ≤
        (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1)) ∧
    (∀ j : Fin d,
      |(adamServerAvg x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K) g t +
          (efficientAdamRun x₁ α β θ eps T
            (logFloorQuantizer k K) (logFloorQuantizer k K) g t).eServer) j| ≤
        (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1)) := by
  let Q := logFloorQuantizer (d := d) k K
  let st : ℕ → EfficientAdamState d N := efficientAdamRun x₁ α β θ eps T Q Q g
  have hΔ_le : ∀ s : ℕ, ∀ i : Fin N, ∀ j : Fin d,
      |adamDelta x₁ α β θ eps T Q Q g s i j| ≤ (2 : ℝ) ^ K := by
    intro s i j
    have h1 := adamDelta_coord_abs_le x₁ α β θ eps T Q Q g hT hβ0 hβ1 hθ0 heps hγ s i j
    rw [abs_of_nonneg hα] at h1
    exact h1.trans hK_ge
  have herr_bound : ∀ s : ℕ,
      (∀ i : Fin N, ∀ j : Fin d, |(st s).eWorker i j| ≤ (2 : ℝ) ^ (K - 1)) ∧
      (∀ j : Fin d, |(st s).eServer j| ≤ (2 : ℝ) ^ (K - 1)) := by
    intro s
    induction s with
    | zero =>
      refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · simp only [st, efficientAdamRun_eWorker_zero, PiLp.zero_apply, abs_zero]
        exact (zpow_pos zero_lt_two (K - 1)).le
      · simp only [st, efficientAdamRun_eServer_zero, PiLp.zero_apply, abs_zero]
        exact (zpow_pos zero_lt_two (K - 1)).le
    | succ s ih =>
      have hw_in : ∀ i : Fin N, ∀ j : Fin d,
          |(-adamDelta x₁ α β θ eps T Q Q g s i + (st s).eWorker i) j| ≤
            (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1) := by
        intro i j
        have hj : (-adamDelta x₁ α β θ eps T Q Q g s i + (st s).eWorker i) j =
            -adamDelta x₁ α β θ eps T Q Q g s i j + (st s).eWorker i j := rfl
        rw [hj]
        calc |-adamDelta x₁ α β θ eps T Q Q g s i j + (st s).eWorker i j|
            ≤ |-adamDelta x₁ α β θ eps T Q Q g s i j| + |(st s).eWorker i j| := abs_add_le _ _
          _ = |adamDelta x₁ α β θ eps T Q Q g s i j| + |(st s).eWorker i j| := by rw [abs_neg]
          _ ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1) := add_le_add (hΔ_le s i j) (ih.1 i j)
      have hw_succ : ∀ i : Fin N, ∀ j : Fin d, |(st (s + 1)).eWorker i j| ≤ (2 : ℝ) ^ (K - 1) := by
        intro i j
        have heq : (st (s + 1)).eWorker i j =
            (-adamDelta x₁ α β θ eps T Q Q g s i + (st s).eWorker i) j -
              logFloorScalar k K ((-adamDelta x₁ α β θ eps T Q Q g s i + (st s).eWorker i) j) := by
          dsimp only [st]
          rw [efficientAdamRun_eWorker_succ, adamWorkerDelta_def]
          rfl
        rw [heq]
        exact (abs_sub_logFloorScalar_bounds hkK (hw_in i j)).2
      have hs_avg : ∀ j : Fin d,
          |adamServerAvg x₁ α β θ eps T Q Q g s j| ≤ (2 : ℝ) ^ K :=
        logFloor_adamServerAvg_abs_le x₁ α β θ eps T k K hkK g s
      have hs_in : ∀ j : Fin d,
          |(adamServerAvg x₁ α β θ eps T Q Q g s + (st s).eServer) j| ≤
            (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1) := by
        intro j
        have hj : (adamServerAvg x₁ α β θ eps T Q Q g s + (st s).eServer) j =
            adamServerAvg x₁ α β θ eps T Q Q g s j + (st s).eServer j := rfl
        rw [hj]
        exact le_trans (abs_add_le _ _) (add_le_add (hs_avg j) (ih.2 j))
      have hs_succ : ∀ j : Fin d, |(st (s + 1)).eServer j| ≤ (2 : ℝ) ^ (K - 1) := by
        intro j
        have heq : (st (s + 1)).eServer j =
            (adamServerAvg x₁ α β θ eps T Q Q g s + (st s).eServer) j -
              logFloorScalar k K ((adamServerAvg x₁ α β θ eps T Q Q g s + (st s).eServer) j) := by
          dsimp only [st]
          rw [efficientAdamRun_eServer_succ, adamServerBroadcast_def]
          rfl
        rw [heq]
        exact (abs_sub_logFloorScalar_bounds hkK (hs_in j)).2
      exact ⟨hw_succ, hs_succ⟩
  obtain ⟨hw_e, hs_e⟩ := herr_bound t
  refine ⟨hw_e, hs_e, fun i j ↦ ?_, fun j ↦ ?_⟩
  · have hj : (-adamDelta x₁ α β θ eps T Q Q g t i + (st t).eWorker i) j =
        -adamDelta x₁ α β θ eps T Q Q g t i j + (st t).eWorker i j := rfl
    rw [hj]
    calc |-adamDelta x₁ α β θ eps T Q Q g t i j + (st t).eWorker i j|
        ≤ |-adamDelta x₁ α β θ eps T Q Q g t i j| + |(st t).eWorker i j| := abs_add_le _ _
      _ = |adamDelta x₁ α β θ eps T Q Q g t i j| + |(st t).eWorker i j| := by rw [abs_neg]
      _ ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1) := add_le_add (hΔ_le t i j) (hw_e i j)
  · have hsum_le : |adamServerAvg x₁ α β θ eps T Q Q g t j| ≤ (2 : ℝ) ^ K :=
      logFloor_adamServerAvg_abs_le x₁ α β θ eps T k K hkK g t j
    have hj : (adamServerAvg x₁ α β θ eps T Q Q g t + (st t).eServer) j =
        adamServerAvg x₁ α β θ eps T Q Q g t j + (st t).eServer j := rfl
    rw [hj]
    exact le_trans (abs_add_le _ _) (add_le_add hsum_le (hs_e j))

/-- Full parameter-driven bit and iteration complexity theorem for Efficient-Adam with
zero-clamped logarithmic quantization: given exponents `k < K` with `α / √((1 - γ) θ) ≤ 2^K` and
`2^k * (24 L √d √(G^2 + ε d) C₃ / (1 - β)) ≤ varepsilon / 2`, every worker and server update
along the trajectory decodes from `LogFloorCode k K` (alphabet size `2 * (K - k).toNat + 3` per
coordinate) and the uniform-pick expected squared gradient norm is at most `varepsilon` once
`T ≥ 16 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₄)^2`. -/
theorem repaired_bit_complexity_quantization {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (k K : ℤ) (hkK : k < K)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T
            (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t).x)
    (hK_ge : α / Real.sqrt ((1 - adamGamma β θ T) * θ) ≤ (2 : ℝ) ^ K)
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC4 d α β θ eps L G T) ^ 2 ≤ (T : ℝ))
    (hk_le : (2 : ℝ) ^ k *
      (24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
        (1 - β)) ≤ varepsilon / 2) :
    Fintype.card (LogFloorCode k K) = 2 * (K - k).toNat + 3 ∧
    (∀ t : ℕ, ∀ ω : Ω,
      (∀ i : Fin N, ∀ j : Fin d, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamWorkerDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t i j) ∧
      (∀ j : Fin d, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamServerBroadcast x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t j)) ∧
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T
          (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon := by
  have hbox : ∀ t : ℕ, ∀ ω : Ω, _ := fun t ω ↦
    logFloorQuantizer_trajectory_in_box x₁ α β θ eps T k K hkK
      (fun m i' ↦ g m i' ω) hT hα.le hβ0 hβ1 hθ0 heps.le hγ hK_ge t
  have hconv := logFloorQuantizer_complexity ℱ F x₁ α β θ eps L F_star varepsilon T k K hkK g
    hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hg_meas hg_bound hg_unbiased
    (fun t _ ω j ↦ (hbox t ω).2.2.2 j)
    (fun t _ i ω j ↦ (hbox t ω).2.2.1 i j)
    hT_ge hk_le
  refine ⟨hconv.1, fun t ω ↦ ⟨fun i j ↦ ?_, fun j ↦ ?_⟩, hconv.2⟩
  · rw [adamWorkerDelta_def, logFloorQuantizer_apply]
    exact exists_logFloorCode_eq hkK.le _
  · rw [adamServerBroadcast_def, logFloorQuantizer_apply]
    exact exists_logFloorCode_eq hkK.le _

/-! ### Closed-Form Repaired Bit Complexity (`Repaired Corollary 1`) -/

/-- Repaired bit-complexity expression `C₅` for zero-augmented logarithmic quantization
(`Repaired Corollary 1`): replaces the paper's unguarded `24 * d` factor and inner `+ 1` with
`48 * √d` and `max (5 / 2) (... + 7 / 2)` so the outer `log₂` argument is strictly positive
and bounds `log₂((2 * (K - k).toNat + 3)^d)`. -/
@[expose] noncomputable def adamRepairedC5 (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) : ℝ :=
  let γ := adamGamma β θ T
  let u := α / Real.sqrt ((1 - γ) * θ)
  let v := 48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
    adamC3 d β θ eps G T / (varepsilon * (1 - β))
  (d : ℝ) * (1 + Real.logb 2 (max (5 / 2) (Real.logb 2 u + Real.logb 2 v + 7 / 2)))

theorem adamRepairedC5_def (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) :
    adamRepairedC5 d α β θ eps L G varepsilon T =
      (d : ℝ) *
        (1 + Real.logb 2
          (max (5 / 2)
            (Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ)) +
              Real.logb 2
                (48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
                  adamC3 d β θ eps G T / (varepsilon * (1 - β))) + 7 / 2))) :=
  rfl

/-- Nonnegativity of `adamRepairedC5` for all hyperparameters. -/
theorem adamRepairedC5_nonneg (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) :
    0 ≤ adamRepairedC5 d α β θ eps L G varepsilon T := by
  rw [adamRepairedC5_def]
  have hmax : (1 : ℝ) ≤
      max (5 / 2)
        (Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ)) +
          Real.logb 2
            (48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
              adamC3 d β θ eps G T / (varepsilon * (1 - β))) + 7 / 2) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hlog : 0 ≤ Real.logb 2
      (max (5 / 2)
        (Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ)) +
          Real.logb 2
            (48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
              adamC3 d β θ eps G T / (varepsilon * (1 - β))) + 7 / 2)) :=
    Real.logb_nonneg one_lt_two hmax
  positivity

/-- Upper exponent `K = ⌈log₂(α / √((1 - γ) θ))⌉` for zero-augmented logarithmic quantization
(`Repaired Corollary 1`). -/
@[expose] noncomputable def logFloorUpperExp (α β θ : ℝ) (T : ℕ) : ℤ :=
  ⌈Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ))⌉

theorem logFloorUpperExp_def (α β θ : ℝ) (T : ℕ) :
    logFloorUpperExp α β θ T =
      ⌈Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ))⌉ := rfl

/-- Lower exponent `k` for zero-augmented logarithmic quantization (`Repaired Corollary 1`),
chosen so `k < logFloorUpperExp α β θ T` and the additive quantization error is at most
`varepsilon / 2`. -/
@[expose] noncomputable def logFloorLowerExp (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) : ℤ :=
  let K := logFloorUpperExp α β θ T
  let v := 48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
    adamC3 d β θ eps G T / (varepsilon * (1 - β))
  if 0 < v then min (K - 1) ⌊-Real.logb 2 v⌋ else K - 1

theorem logFloorLowerExp_def (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) :
    logFloorLowerExp d α β θ eps L G varepsilon T =
      let K := logFloorUpperExp α β θ T
      let v := 48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
        adamC3 d β θ eps G T / (varepsilon * (1 - β))
      if 0 < v then min (K - 1) ⌊-Real.logb 2 v⌋ else K - 1 := rfl

theorem logFloorLowerExp_lt_upperExp (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) :
    logFloorLowerExp d α β θ eps L G varepsilon T < logFloorUpperExp α β θ T := by
  dsimp [logFloorLowerExp]
  split_ifs
  · exact lt_of_le_of_lt (min_le_left _ _) (by omega)
  · omega

theorem logFloorUpperExp_pow_ge {α β θ : ℝ} {T : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hγ : β < 1 - θ / (T : ℝ)) :
    α / Real.sqrt ((1 - adamGamma β θ T) * θ) ≤ (2 : ℝ) ^ (logFloorUpperExp α β θ T) := by
  obtain ⟨_, _, _, _, _, hγ_lt1, _⟩ := adam_schedule_bounds hT hβ0 hθ0 hθ1 hγ
  have h1mγ : 0 < 1 - adamGamma β θ T := sub_pos.mpr hγ_lt1
  have hu_pos : 0 < α / Real.sqrt ((1 - adamGamma β θ T) * θ) := by positivity
  rw [← Real.rpow_intCast, logFloorUpperExp]
  calc α / Real.sqrt ((1 - adamGamma β θ T) * θ)
      = (2 : ℝ) ^ Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ)) :=
        (Real.rpow_logb zero_lt_two (by norm_num) hu_pos).symm
    _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (α / Real.sqrt ((1 - adamGamma β θ T) * θ))⌉ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _)

theorem logFloorLowerExp_pow_mul_le {d : ℕ} {α β θ eps L G varepsilon : ℝ} {T : ℕ}
    (hL : 0 ≤ L) (hβ1 : β < 1) (hvar_pos : 0 < varepsilon) :
    (2 : ℝ) ^ (logFloorLowerExp d α β θ eps L G varepsilon T) *
      (24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
        (1 - β)) ≤ varepsilon / 2 := by
  have hc3_nn : 0 ≤ adamC3 d β θ eps G T := Real.sqrt_nonneg _
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  let c : ℝ :=
    24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T / (1 - β)
  let v : ℝ :=
    48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
      (varepsilon * (1 - β))
  have hc_nn : 0 ≤ c := by positivity
  have hv_eq : v = 2 * c / varepsilon := by
    dsimp [v, c]
    field_simp [hvar_pos.ne', h1mβ.ne']
    ring
  dsimp [logFloorLowerExp]
  change (2 : ℝ) ^ (if 0 < v then min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋
      else logFloorUpperExp α β θ T - 1) * c ≤ varepsilon / 2
  split_ifs with hv_pos
  · have hk_le : ((min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋ : ℤ) : ℝ) ≤
        -Real.logb 2 v :=
      le_trans (Int.cast_le.mpr (min_le_right _ _)) (Int.floor_le _)
    have hpow_le : (2 : ℝ) ^ (min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋) ≤ v⁻¹ := by
      rw [← Real.rpow_intCast]
      calc (2 : ℝ) ^ ((min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋ : ℤ) : ℝ)
          ≤ (2 : ℝ) ^ (-Real.logb 2 v) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
        _ = ((2 : ℝ) ^ Real.logb 2 v)⁻¹ := Real.rpow_neg zero_le_two _
        _ = v⁻¹ := by rw [Real.rpow_logb zero_lt_two (by norm_num) hv_pos]
    have hmul_v : (2 : ℝ) ^ (min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋) * v ≤ 1 := by
      calc (2 : ℝ) ^ (min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋) * v
          ≤ v⁻¹ * v := mul_le_mul_of_nonneg_right hpow_le hv_pos.le
        _ = 1 := inv_mul_cancel₀ hv_pos.ne'
    have hc_eq : c = v * (varepsilon / 2) := by
      rw [hv_eq]
      field_simp [hvar_pos.ne']
    rw [hc_eq, ← mul_assoc]
    calc ((2 : ℝ) ^ (min (logFloorUpperExp α β θ T - 1) ⌊-Real.logb 2 v⌋) * v) *
          (varepsilon / 2)
        ≤ 1 * (varepsilon / 2) := mul_le_mul_of_nonneg_right hmul_v (by positivity)
      _ = varepsilon / 2 := one_mul _
  · have hv_nn : 0 ≤ v := by positivity
    have hv_zero : v = 0 := le_antisymm (not_lt.mp hv_pos) hv_nn
    have hc_zero : c = 0 := by
      have hc_eq : c = v * (varepsilon / 2) := by
        rw [hv_eq]
        field_simp [hvar_pos.ne']
      rw [hc_eq, hv_zero, zero_mul]
    rw [hc_zero, mul_zero]
    positivity

theorem logb_card_logFloorCode_le_repairedC5 (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) :
    let k := logFloorLowerExp d α β θ eps L G varepsilon T
    let K := logFloorUpperExp α β θ T
    Real.logb 2 (Fintype.card (Fin d → LogFloorCode k K) : ℝ) ≤
      adamRepairedC5 d α β θ eps L G varepsilon T := by
  intro k K
  let u : ℝ := α / Real.sqrt ((1 - adamGamma β θ T) * θ)
  let v : ℝ :=
    48 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
      (varepsilon * (1 - β))
  let M : ℝ := max (5 / 2) (Real.logb 2 u + Real.logb 2 v + 7 / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hkK : k < K := logFloorLowerExp_lt_upperExp d α β θ eps L G varepsilon T
  have hdiff_pos : 0 < K - k := Int.sub_pos.mpr hkK
  have htoNat : ((K - k).toNat : ℝ) = (K : ℝ) - (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hdiff_pos.le
  have hcard_eq : (Fintype.card (LogFloorCode k K) : ℝ) = 2 * ((K : ℝ) - (k : ℝ)) + 3 := by
    rw [card_logFloorCode]
    push_cast [htoNat]
    ring
  have hcard_le : (Fintype.card (LogFloorCode k K) : ℝ) ≤ 2 * M := by
    rw [hcard_eq]
    by_cases hcase : k = K - 1
    · have hfive : 2 * ((K : ℝ) - (k : ℝ)) + 3 = 5 := by
        rw [hcase]
        push_cast
        ring
      rw [hfive]
      have hM_ge : (5 / 2 : ℝ) ≤ M := le_max_left _ _
      linarith
    · have hv_pos : 0 < v := by
        by_contra hv_le
        apply hcase
        dsimp [k, logFloorLowerExp]
        change (if 0 < v then min (K - 1) ⌊-Real.logb 2 v⌋ else K - 1) = K - 1
        simp only [hv_le, ↓reduceIte]
      have hk_eq : k = ⌊-Real.logb 2 v⌋ := by
        dsimp [k, logFloorLowerExp]
        change (if 0 < v then min (K - 1) ⌊-Real.logb 2 v⌋ else K - 1) = ⌊-Real.logb 2 v⌋
        simp only [hv_pos, ↓reduceIte]
        by_cases hmin : K - 1 ≤ ⌊-Real.logb 2 v⌋
        · exfalso
          apply hcase
          dsimp [k, logFloorLowerExp]
          change (if 0 < v then min (K - 1) ⌊-Real.logb 2 v⌋ else K - 1) = K - 1
          simp only [hv_pos, ↓reduceIte, min_eq_left hmin]
        · exact min_eq_right (le_of_not_ge hmin)
      have hK_lt : (K : ℝ) < Real.logb 2 u + 1 := Int.ceil_lt_add_one _
      have hk_gt : -Real.logb 2 v - 1 < (k : ℝ) := by
        rw [hk_eq]
        linarith [Int.lt_floor_add_one (-Real.logb 2 v)]
      have hdiff_lt : (K : ℝ) - (k : ℝ) < Real.logb 2 u + Real.logb 2 v + 2 := by linarith
      have hM_ge : Real.logb 2 u + Real.logb 2 v + 7 / 2 ≤ M := le_max_right _ _
      linarith
  have hcard_pos : (0 : ℝ) < Fintype.card (LogFloorCode k K) := by
    rw [card_logFloorCode]
    positivity
  have hlog_card : Real.logb 2 (Fintype.card (LogFloorCode k K) : ℝ) ≤ 1 + Real.logb 2 M := by
    calc Real.logb 2 (Fintype.card (LogFloorCode k K) : ℝ)
        ≤ Real.logb 2 (2 * M) := Real.logb_le_logb_of_le one_lt_two hcard_pos hcard_le
      _ = Real.logb 2 2 + Real.logb 2 M := Real.logb_mul (by norm_num) hM_pos.ne'
      _ = 1 + Real.logb 2 M := by rw [Real.logb_self_eq_one one_lt_two]
  have hfin_card : (Fintype.card (Fin d → LogFloorCode k K) : ℝ) =
      (Fintype.card (LogFloorCode k K) : ℝ) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  rw [hfin_card, Real.logb, Real.log_pow, mul_div_assoc, ← Real.logb]
  rw [adamRepairedC5_def]
  exact mul_le_mul_of_nonneg_left hlog_card (Nat.cast_nonneg d)

/-- Hyperparameter-level existence of logarithmic quantizer exponents `k < K` achieving both
the trajectory box bound, the `varepsilon / 2` quantization error budget, and the closed-form
bit-complexity bound `adamRepairedC5`. -/
theorem exists_logFloor_exponents {d : ℕ} {α β θ eps L G varepsilon : ℝ} {T : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hγ : β < 1 - θ / (T : ℝ)) (hL : 0 ≤ L) (hvar_pos : 0 < varepsilon) :
    ∃ k K : ℤ, k < K ∧
      α / Real.sqrt ((1 - adamGamma β θ T) * θ) ≤ (2 : ℝ) ^ K ∧
      (2 : ℝ) ^ k *
        (24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
          (1 - β)) ≤ varepsilon / 2 ∧
      Real.logb 2 (Fintype.card (Fin d → LogFloorCode k K) : ℝ) ≤
        adamRepairedC5 d α β θ eps L G varepsilon T :=
  ⟨logFloorLowerExp d α β θ eps L G varepsilon T, logFloorUpperExp α β θ T,
    logFloorLowerExp_lt_upperExp d α β θ eps L G varepsilon T,
    logFloorUpperExp_pow_ge hT hα hβ0 hθ0 hθ1 hγ,
    logFloorLowerExp_pow_mul_le hL hβ1 hvar_pos,
    logb_card_logFloorCode_le_repairedC5 d α β θ eps L G varepsilon T⟩

/-- Closed-form bit and iteration complexity theorem for Efficient-Adam with zero-clamped
logarithmic quantization (`Repaired Corollary 1`): with `k = logFloorLowerExp ...` and
`K = logFloorUpperExp ...`, `k < K`, every worker and server update along the trajectory decodes
from `LogFloorCode k K` using at most `adamRepairedC5` bits per iteration (`log₂` of the
message alphabet `(Fin d → LogFloorCode k K)`), and the uniform-pick expected squared gradient
norm is at most `varepsilon` once
`T ≥ 16 (G^2 + ε d) / ((1 - β)^2 α^2 varepsilon^2) * (F(x₁) - F* + C₄)^2`. -/
theorem bit_complexity_quantization {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ} [NeZero N]
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L F_star varepsilon : ℝ) (T : ℕ)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lb : ∀ x, F_star ≤ F x)
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hvar_pos : 0 < varepsilon)
    (hg_meas : ∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i))
    (hg_bound : ∀ t < T, ∀ i, ∀ ω, ‖g t i ω‖ ≤ G)
    (hg_unbiased : ∀ t < T, ∀ i,
      volume[g t i | ℱ t] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T
            (logFloorQuantizer (logFloorLowerExp d α β θ eps L G varepsilon T)
              (logFloorUpperExp α β θ T))
            (logFloorQuantizer (logFloorLowerExp d α β θ eps L G varepsilon T)
              (logFloorUpperExp α β θ T))
            (fun m i' ↦ g m i' ω) t).x)
    (hT_ge : 16 * (G ^ 2 + eps * (d : ℝ)) / ((1 - β) ^ 2 * α ^ 2 * varepsilon ^ 2) *
      (F x₁ - F_star + adamC4 d α β θ eps L G T) ^ 2 ≤ (T : ℝ)) :
    let k := logFloorLowerExp d α β θ eps L G varepsilon T
    let K := logFloorUpperExp α β θ T
    k < K ∧
    Fintype.card (LogFloorCode k K) = 2 * (K - k).toNat + 3 ∧
    Real.logb 2 (Fintype.card (Fin d → LogFloorCode k K) : ℝ) ≤
      adamRepairedC5 d α β θ eps L G varepsilon T ∧
    (∀ t : ℕ, ∀ ω : Ω,
      (∀ i : Fin N, ∀ j : Fin d, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamWorkerDelta x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t i j) ∧
      (∀ j : Fin d, ∃ c : LogFloorCode k K,
        decodeLogFloorCode k K c =
          adamServerBroadcast x₁ α β θ eps T (logFloorQuantizer k K) (logFloorQuantizer k K)
            (fun m i' ↦ g m i' ω) t j)) ∧
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖gradient F
        (efficientAdamRun x₁ α β θ eps T
          (logFloorQuantizer k K) (logFloorQuantizer k K)
          (fun m i' ↦ g m i' ω) t).x‖ ^ 2 ∂volume ≤
      varepsilon := by
  intro k K
  have hkK : k < K := logFloorLowerExp_lt_upperExp d α β θ eps L G varepsilon T
  have hK_ge : α / Real.sqrt ((1 - adamGamma β θ T) * θ) ≤ (2 : ℝ) ^ K :=
    logFloorUpperExp_pow_ge hT hα hβ0 hθ0 hθ1 hγ
  have hk_le : (2 : ℝ) ^ k *
      (24 * L * Real.sqrt d * Real.sqrt (G ^ 2 + eps * (d : ℝ)) * adamC3 d β θ eps G T /
        (1 - β)) ≤ varepsilon / 2 :=
    logFloorLowerExp_pow_mul_le hL hβ1 hvar_pos
  have hrep := repaired_bit_complexity_quantization ℱ F x₁ α β θ eps L F_star varepsilon T k K hkK
    g hF_diff hF_lb hL hF_lip hT hα hβ0 hβ1 hθ0 hθ1 heps hγ hG hvar_pos
    hg_meas hg_bound hg_unbiased hK_ge hT_ge hk_le
  exact ⟨hkK, hrep.1, logb_card_logFloorCode_le_repairedC5 d α β θ eps L G varepsilon T,
    hrep.2.1, hrep.2.2⟩

end Papers.arxiv_2205_14473

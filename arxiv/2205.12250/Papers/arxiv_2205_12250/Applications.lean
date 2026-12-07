module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.EfficientAlgorithm
public import Papers.arxiv_2205_12250.TanhExample

/-!
# Activation Instantiations (`tanh`, `ReLU`) and First-Layer Rescaling (`theremark`)

Instantiates Theorem 1 (`thm:smooththm`) for `tanhAct`, Theorems 2–3 (`thm:roughthm`,
`thm:efficient_multiplicative_error`) for `reluAct`, establishes an unconditional non-vacuity
witness for Theorem 1 (`exists_smooth_superpoly_decay_nonvacuous`), and formalizes the first-layer
weight rescaling equivalence in Remark 1 (`theremark`) in Lean with standard axioms.

## Main declarations

* `tanh_superpoly_decay`: Theorem 1 (`thm:smooththm`) instantiated for `tanhAct`
  (`main_jml.tex:517`).
* `exists_smooth_superpoly_decay_nonvacuous`: unconditional non-vacuity witness for
  `smooth_activation_superpoly_decay` using `tanhAct`.
* `relu_poly_lower_bound`: Theorem 2 (`thm:roughthm`) instantiated for `reluAct` with decay rate
  `K = 3` (`main_jml.tex:519`).
* `relu_efficient_multiplicative_error`: Theorem 3 (`thm:efficient_multiplicative_error`)
  instantiated for `reluAct` (`main_jml.tex:519`).
* `rescaled_singleNeuron_zero_bias`, `rescaled_twoLayerNN_zero_bias`,
  `slaterAdaptiveCutoff_smul_eq_div`: first-layer rescaling identities for Remark 1 (`theremark`,
  `main_jml.tex:524-531`).

## Source correspondence

* Section 4 (`main_jml.tex:514-531`, Table 1 `tab:activationexamples`, Remark `theremark`) of
  `arXiv:2205.12250v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators

/-! ### 1. Applications of Theorems 1–3 to `tanh` and `ReLU` -/
section ConcreteActivations

/-- Application of Theorem 1 (`thm:smooththm`, `main_jml.tex:517`): for `tanhAct`, under Xavier or
He initialization (`0 < ctilde`) and polynomial width `m(n) ≤ C_m n^{C'}`, with probability
tending to `1` over `W`, `𝔼_{a|W}[‖𝒜 f_{W,a,b}‖_𝒩^2]` decays faster than `n^{-M}` for every
`M : ℝ`. -/
theorem tanh_superpoly_decay {d : ℕ} (hd : 0 < d) {ctilde : ℝ} (hct : 0 < ctilde)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C')
    (b : ∀ n, Fin (m n) → ℝ) (M : ℝ) :
    ∃ (C_typ : ℝ) (C_M : ℝ), 1 < C_typ ∧ 0 < C_M ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ W : Fin (m n) → Config n d,
          IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
          (∫ a : Fin (m n) → ℝ,
            rhoNormSq (gaussEnv d) (antisym (twoLayerNN tanhAct W a (b n)))
              ∂(xavierHeAMeasure (m n) ctilde)) ≤
            C_M * (n : ℝ) ^ (-M) :=
  smooth_activation_superpoly_decay hd hasFourierInversionDeg_tanhAct
    hasPolyOriginBound_tanhHat isSmoothActivation_tanhHat hct hm_pos hm_poly b M

/-- Unconditional non-vacuity witness for Theorem 1 (`smooth_activation_superpoly_decay`) using
`tanhAct` in dimension `d = 1` under Xavier initialization (`ctilde = 1`), width `m(n) = n + 1`,
zero biases, and decay exponent `M = 2`: asymptotically the typical weight locus is nonempty with
probability tending to `1`, and every `W` on it satisfies the `O(n^{-2})` upper bound. -/
theorem exists_smooth_superpoly_decay_nonvacuous :
    ∃ (C_typ C_M : ℝ), 1 < C_typ ∧ 0 < C_M ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (n + 1) n 1 1).real
        {W | IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        0 < (xavierHeWMeasure (n + 1) n 1 1).real
            {W | IsTypicalWeightMat C_typ 1 (concreteDelta 1) W} ∧
          {W : Fin (n + 1) → Config n 1 |
            IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}.Nonempty ∧
          ∀ W : Fin (n + 1) → Config n 1,
            IsTypicalWeightMat C_typ 1 (concreteDelta 1) W →
            0 ≤ (∫ a : Fin (n + 1) → ℝ,
              rhoNormSq (gaussEnv 1) (antisym (twoLayerNN tanhAct W a 0))
                ∂(xavierHeAMeasure (n + 1) 1)) ∧
            (∫ a : Fin (n + 1) → ℝ,
              rhoNormSq (gaussEnv 1) (antisym (twoLayerNN tanhAct W a 0))
                ∂(xavierHeAMeasure (n + 1) 1)) ≤
              C_M * (n : ℝ) ^ (-(2 : ℝ)) := by
  have hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℝ) ≤ C_m * (n : ℝ) ^ (1 : ℝ) := by
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.rpow_one]
    push_cast
    linarith
  obtain ⟨C_typ, C_M, hC_typ, hC_M, htend, hdecay⟩ :=
    tanh_superpoly_decay (d := 1) Nat.one_pos (ctilde := 1) zero_lt_one
      (m := fun n ↦ n + 1) (fun n ↦ Nat.succ_pos n) hm_poly (fun _ ↦ 0) 2
  refine ⟨C_typ, C_M, hC_typ, hC_M, htend, ?_⟩
  filter_upwards [htend.eventually (lt_mem_nhds zero_lt_one), hdecay] with n hpos_prob hn_decay
  have hne : {W : Fin (n + 1) → Config n 1 |
      IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hpos_prob
    exact lt_irrefl 0 hpos_prob
  refine ⟨hpos_prob, hne, fun W hW ↦ ⟨?_, hn_decay W hW⟩⟩
  exact integral_nonneg fun a ↦ rhoNormSq_nonneg (gaussEnv 1) _

/-- Application of Theorem 2 (`thm:roughthm`, `main_jml.tex:519`): for `reluAct` (rough with tail
decay `K = 3`), with probability tending to `1` over `W` under Xavier/He initialization
(`1/2 ≤ ctilde ≤ 2`), `𝔼_{a|W}[‖𝒜 f_{W,a,0}‖_𝒩^2] ≥ c_lb n^{-(3 + 6/d)} (log n)^{-p_lb}`. -/
theorem relu_poly_lower_bound {d : ℕ} (hd : 0 < d) {ctilde : ℝ}
    (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C') :
    ∃ (C_typ c_lb : ℝ) (p_lb : ℕ), 1 < C_typ ∧ 0 < c_lb ∧
      Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ W : Fin (m n) → Config n d,
          IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
          c_lb * (n : ℝ) ^ (-(3 + 6 / (d : ℝ))) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) ≤
            ∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN reluAct W a 0))
                ∂(xavierHeAMeasure (m n) ctilde) := by
  have h := rough_activation_poly_lower_bound hd hasFourierInversionDeg_reluAct
    hasPolyOriginBound_reluHat isGeneralizedRoughActivation_reluHat hct_lo hct_hi hm_pos hm_poly
  simpa [show (1 + 2 / (d : ℝ)) * (3 : ℝ) = 3 + 6 / (d : ℝ) from by ring] using h

/-- Application of Theorem 3 (`thm:efficient_multiplicative_error`, `main_jml.tex:519`): for
`reluAct`, the deterministic Slater-sum algorithm achieves any inverse-polynomial relative error
`ε(n)` with polynomial Slater determinant count and evaluation operation count. -/
theorem relu_efficient_multiplicative_error {d : ℕ} (hd : 0 < d) {ctilde : ℝ}
    (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C')
    {ε : ℕ → ℝ} {c_ε M_ε : ℝ} (hc_ε : 0 < c_ε)
    (hε : ∀ᶠ n : ℕ in atTop, c_ε * (n : ℝ) ^ (-M_ε) ≤ ε n) :
    ∃ (C_typ : ℝ) (D_ε D_N : ℕ) (C_det : ℝ) (D_det : ℕ),
      1 < C_typ ∧ 0 < C_det ∧
      let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((D_ε : ℝ) / 3)
      let N : ℕ → ℕ := fun n ↦ n ^ D_N + 1
      let S : ∀ (n : ℕ),
          (Fin (m n) → Config n d) → (Fin (m n) → ℝ) → (Fin (m n) → ℝ) → Config n d → ℂ :=
        fun n W a b ↦
          slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) (T n) (N n) W a b
      (∀ (n : ℕ) (W : Fin (m n) → Config n d) (a b : Fin (m n) → ℝ),
          IsAntisymmetric (S n W a b)) ∧
        (∀ᶠ n : ℕ in atTop,
          (slaterDetCount (m n) (N n) : ℝ) ≤ C_det * (n : ℝ) ^ D_det ∧
          (slaterEvalOpsCount (m n) n (N n) : ℝ) ≤ C_det * (n : ℝ) ^ (D_det + 3)) ∧
        Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
          {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
        ∀ᶠ n : ℕ in atTop,
          ∀ W : Fin (m n) → Config n d,
            IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
            0 < (∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN reluAct W a 0))
                ∂(xavierHeAMeasure (m n) ctilde)) ∧
            (∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d)
                (fun x ↦ S n W a 0 x - antisym (twoLayerNN reluAct W a 0) x)
                ∂(xavierHeAMeasure (m n) ctilde)) ≤
              ε n * ∫ a : Fin (m n) → ℝ,
                rhoNormSq (gaussEnv d) (antisym (twoLayerNN reluAct W a 0))
                  ∂(xavierHeAMeasure (m n) ctilde) ∧
            ∀ b : Fin (m n) → ℝ,
              (∫ a : Fin (m n) → ℝ,
                rhoNormSq (gaussEnv d)
                  (fun x ↦ S n W a b x - antisym (twoLayerNN reluAct W a b) x)
                  ∂(xavierHeAMeasure (m n) ctilde)) ≤
                ε n * ∫ a : Fin (m n) → ℝ,
                  rhoNormSq (gaussEnv d) (antisym (twoLayerNN reluAct W a 0))
                    ∂(xavierHeAMeasure (m n) ctilde) :=
  efficient_multiplicative_error hd hasFourierInversionDeg_reluAct hasPolyOriginBound_reluHat
    isGeneralizedRoughActivation_reluHat hct_lo hct_hi hm_pos hm_poly hc_ε hε

end ConcreteActivations

/-! ### 2. First-Layer Weight Rescaling (`theremark`) -/
section WeightRescalingRemark

/-- Rescaling the activation argument `y ↦ τ(r * y)` at zero bias equals rescaling the first-layer
weight vector `w ↦ r • w` (`theremark`, `main_jml.tex:530`). -/
theorem rescaled_singleNeuron_zero_bias {n d : ℕ} (τ : ℝ → ℂ) (r : ℝ) (w : Config n d) :
    singleNeuron (fun y ↦ τ (r * y)) w 0 = singleNeuron τ (r • w) 0 := by
  ext x
  simp only [singleNeuron_apply, add_zero, configInner_def, Pi.smul_apply, real_inner_smul_left,
    Finset.mul_sum]

/-- Rescaling the activation argument `y ↦ τ(r * y)` across a two-layer network at zero bias
equals rescaling all first-layer weight vectors `W k ↦ r • W k` (`theremark`). -/
theorem rescaled_twoLayerNN_zero_bias {m n d : ℕ} (τ : ℝ → ℂ) (r : ℝ)
    (W : Fin m → Config n d) (a : Fin m → ℝ) :
    twoLayerNN (fun y ↦ τ (r * y)) W a 0 = twoLayerNN τ (fun k ↦ r • W k) a 0 := by
  ext x
  simp only [twoLayerNN_apply, Pi.zero_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rescaled_singleNeuron_zero_bias]

/-- Under first-layer weight rescaling `w ↦ r • w` (`0 < r`), the interior adaptive infrared
cutoff `(2 √d ‖r • w‖_∞)⁻¹` equals `t₀ / r` where `t₀ = (2 √d ‖w‖_∞)⁻¹` (`theremark`,
`main_jml.tex:527`). -/
theorem slaterAdaptiveCutoff_smul_eq_div {n d : ℕ} (r : ℝ) (hr : 0 < r) (w : Config n d)
    (hw : r ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) :
    slaterAdaptiveCutoff (r • w) = (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ / r := by
  rw [slaterAdaptiveCutoff_def, configSupNorm_smul, abs_of_pos hr]
  have hdiv : (2 * Real.sqrt (d : ℝ) * (r * configSupNorm w))⁻¹ =
      (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ / r := by
    rw [show 2 * Real.sqrt (d : ℝ) * (r * configSupNorm w) =
      (2 * Real.sqrt (d : ℝ) * configSupNorm w) * r by ring,
      mul_inv, div_eq_mul_inv]
  rw [hdiv]
  exact max_eq_left ((one_le_div hr).mpr hw)

end WeightRescalingRemark

end Papers.arxiv_2205_12250

end

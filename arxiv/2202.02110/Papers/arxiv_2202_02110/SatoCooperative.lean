module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.AwgnConverse
public import Papers.arxiv_2202_02110.SatoOptimization

/-!
# Cooperative Sato Effective Channel, Blockwise Amplitude Equalization, and Outage Tail Bound

This module develops the measure-theoretic reduction and Berry–Esseen outage tail lower bound for
the cooperative Sato outer bound in Appendix B (,
`\eqref{eq:id_het_bl}`–`\eqref{eq:converse_prob_lb}`) of Marcel Mross, Pin-Hsun Lin, and Eduard A.
Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v1`).

At the optimal correlation $\rho_1 = \sqrt{h_1 / h_2}$ ($0 \le h_1 < h_2$), the stronger receiver's
output $Y_{2,i}$ is a sufficient statistic for $X_i$ given $(Y_{1,i}, Y_{2,i})$. Consequently, the
correlated broadcast channel factors through the independent heterogeneous-gain point-to-point
channel `coopEffectiveKernel h₁ h₂ n₁ n₂` (gain `h₂` on coordinates `i < n₂` and gain `h₁` on
coordinates `i ≥ n₂`) plus independent auxiliary Gaussian noise. Within the `n₂`-prefix and
`(n₁ - n₂)`-suffix subspaces, blockwise orthogonal rotations equalize per-coordinate amplitudes
while preserving the quadratic Gaussian information density and standard Gaussian noise law.

## Main declarations

- **Prefix/suffix decomposition**: `prefixVec`, `suffixVec`, `norm_sq_prefixVec_le`,
  `norm_sq_eq_prefixVec_add_suffixVec`.
- **Sato dispersion inequalities**: `satoVAddOpt_nonpos`, `satoVOpt_le_vRho1_rhoOpt`.
- **Sufficient-statistic factorization**: `correlatedHbgbcKernel_rhoOpt_eq_comp`,
  `coopGainProfile`, `coopEffectiveKernel`, `hbChannelKernel_rhoOpt_eq_map_coopEffectiveKernel`.
- **Cooperative densities & reference measure**: `coopEffectiveDensity`,
  `coopEffectiveRefDensity`, `coopEffectiveRefMeasure`, `coopEffectiveKernel_eq_withDensity`,
  `coopEffectiveRefMeasure_eq_withDensity`, `coopEffective_infoDensity_eq_sum`.
- **Outage lower bound**: `coopSatoOutageConst`, `coopSatoOutageConst_nonneg`,
  `coop_spc_outage_lower_bound`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Appendix B (`\eqref{eq:id_het_bl}`–`\eqref{eq:converse_prob_lb}`, lines 391–435):
  `coopGainProfile`, `coopEffectiveKernel`, `coopEffectiveDensity`, `coopEffectiveRefDensity`,
  `coop_spc_outage_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Prefix and suffix coordinate projections -/

/-- Prefix truncation of an `n₁`-length codeword onto its first `n₂` coordinates (`n₂ ≤ n₁`). -/
@[expose] def prefixVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x : EuclideanSpace ℝ (Fin n₁)) :
    EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 (fun j : Fin n₂ ↦ x (Fin.castLE hn j))

/-- Coordinate formula for `prefixVec`. -/
theorem prefixVec_apply {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x : EuclideanSpace ℝ (Fin n₁))
    (j : Fin n₂) :
    prefixVec hn x j = x (Fin.castLE hn j) := rfl

/-- The squared norm of `prefixVec hn x` is at most `‖x‖ ^ 2`. -/
theorem norm_sq_prefixVec_le {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x : EuclideanSpace ℝ (Fin n₁)) :
    ‖prefixVec hn x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have himg : ∑ j : Fin n₂, (prefixVec hn x j) ^ 2 =
      ∑ i ∈ Finset.univ.image (Fin.castLE hn), x i ^ 2 := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.castLE_injective hn h)]
    rfl
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Split an `n₁`-length vector (`n₂ ≤ n₁`) into its `(n₁ - n₂)`-suffix. -/
@[expose] def suffixVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x : EuclideanSpace ℝ (Fin n₁)) :
    EuclideanSpace ℝ (Fin (n₁ - n₂)) :=
  WithLp.toLp 2 (fun k : Fin (n₁ - n₂) ↦ x ⟨n₂ + k.1, by omega⟩)

/-- Coordinate formula for `suffixVec`. -/
theorem suffixVec_apply {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x : EuclideanSpace ℝ (Fin n₁))
    (k : Fin (n₁ - n₂)) :
    suffixVec hn x k = x ⟨n₂ + k.1, by omega⟩ := rfl

/-- Exact energy partition `‖x‖ ^ 2 = ‖prefixVec hn x‖ ^ 2 + ‖suffixVec hn x‖ ^ 2`. -/
theorem norm_sq_eq_prefixVec_add_suffixVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁)
    (x : EuclideanSpace ℝ (Fin n₁)) :
    ‖x‖ ^ 2 = ‖prefixVec hn x‖ ^ 2 + ‖suffixVec hn x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
  rw [← Fintype.sum_equiv fEquiv (fun u ↦ x (fEquiv u) ^ 2) (fun i ↦ x i ^ 2) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  congr 1

/-! ### Sato dispersion inequalities -/

/-- For $0 \le h_1 \le h_2$ and $0 \le \mathsf{P}$, the optimal Sato additional dispersion term
satisfies $\mathsf{V}_{\mathrm{s,a}}^*(h_1, h_2, \mathsf{P}) \le 0$. -/
theorem satoVAddOpt_nonpos {h₁ h₂ P : ℝ} (hh₁ : 0 ≤ h₁) (h12 : h₁ ≤ h₂) (hP : 0 ≤ P) :
    satoVAddOpt h₁ h₂ P ≤ 0 := by
  have hh₂ : 0 ≤ h₂ := hh₁.trans h12
  rw [satoVAddOpt_def]
  split_ifs with hlt
  · have hd1 : 0 < (1 + h₁ * P) ^ 2 := by positivity
    have hd2 : 0 < (1 + h₂ * P) ^ 2 := by positivity
    rw [sub_nonpos, div_le_div_iff₀ hd1 hd2]
    have hmul_lt : h₁ * h₂ * P ^ 2 ≤ 1 := by
      by_cases hh : h₁ * h₂ = 0
      · simp [hh]
      · have hh_pos : 0 < h₁ * h₂ := lt_of_le_of_ne (mul_nonneg hh₁ hh₂) (Ne.symm hh)
        exact ((lt_div_iff₀' hh_pos).mp hlt).le
    have hdiff : 4 * h₂ * P * (1 + h₁ * P) ^ 2 - 4 * h₁ * P * (1 + h₂ * P) ^ 2 =
        4 * P * ((h₂ - h₁) * (1 - h₁ * h₂ * P ^ 2)) := by ring
    have hprod_nn : 0 ≤ 4 * P * ((h₂ - h₁) * (1 - h₁ * h₂ * P ^ 2)) :=
      mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hmul_lt))
    linarith
  · exact le_rfl

/-- Therefore `satoVOpt h₁ h₂ p P ≤ vRho1 h₁ h₂ p P (rhoOpt h₁ h₂)` for `0 ≤ h₁ < h₂`, `0 ≤ P`,
and `p ≤ 1`. -/
theorem satoVOpt_le_vRho1_rhoOpt {h₁ h₂ p P : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂)
    (h12 : h₁ < h₂) (hp₁ : p ≤ 1) (hP : 0 ≤ P) :
    satoVOpt h₁ h₂ p P ≤ vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) := by
  have hopt := (hRho_rhoOpt hh₁ hh₂ h12).2.2
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hvadd : satoVAddOpt h₁ h₂ P ≤ 0 := satoVAddOpt_nonpos hh₁ h12.le hP
  rw [satoVOpt_def, vRho1_def, hopt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

/-! ### Sufficient-statistic factorization at $\rho_1 = \sqrt{h_1 / h_2}$ -/

/-- At optimal correlation $\rho_1 = \sqrt{h_1 / h_2}$ ($0 \le h_1 < h_2$), $Y_2$ is a sufficient
statistic for $X$ given $(Y_1, Y_2)$: `correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂) x` is the
pushforward of `(awgnSingleKernel h₂ x).prod (gaussianReal 0 1)` under the `x`-independent map
`(y₂, w₁) ↦ (a y₂ + σ w₁, y₂)` with `a = √(h₁ / h₂)` and `σ = √(1 - h₁ / h₂)`. -/
theorem correlatedHbgbcKernel_rhoOpt_eq_comp {h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (h12 : h₁ < h₂) (x : ℝ) :
    correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂) x =
      ((awgnSingleKernel h₂ x).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (Real.sqrt (h₁ / h₂) * p.1 + Real.sqrt (1 - h₁ / h₂) * p.2, p.1)) := by
  let a : ℝ := Real.sqrt (h₁ / h₂)
  let σ : ℝ := Real.sqrt (1 - h₁ / h₂)
  have hdiv0 : 0 ≤ h₁ / h₂ := div_nonneg hh₁ hh₂.le
  have hdiv1 : h₁ / h₂ < 1 := (div_lt_one hh₂).mpr h12
  have h1m : 0 ≤ 1 - h₁ / h₂ := by linarith
  let rot : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ (a * z.1 + σ * z.2, σ * z.1 - a * z.2)
  have hrot_meas : Measurable rot := by fun_prop
  have hrot_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map rot =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    let rFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 ![a * v 0 + σ * v 1, σ * v 0 - a * v 1]
    have hr_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖rFun v‖ = ‖v‖ := fun v ↦ by
      have hsum : a ^ 2 + σ ^ 2 = 1 := by
        dsimp only [a, σ]; rw [Real.sq_sqrt hdiv0, Real.sq_sqrt h1m]; ring
      have hsq : ‖rFun v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        change (a * v 0 + σ * v 1) ^ 2 + (σ * v 0 - a * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
        calc (a * v 0 + σ * v 1) ^ 2 + (σ * v 0 - a * v 1) ^ 2
            = (a ^ 2 + σ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
          _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hsum, one_mul]
      nlinarith [norm_nonneg (rFun v), norm_nonneg v]
    let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := rFun
        invFun := rFun
        map_add' := fun v w ↦ by
          ext i; fin_cases i <;> simp [rFun] <;> ring
        map_smul' := fun c v ↦ by
          ext i; fin_cases i <;> simp [rFun] <;> ring
        left_inv := fun v ↦ by
          have hsum : a ^ 2 + σ ^ 2 = 1 := by
            dsimp only [a, σ]; rw [Real.sq_sqrt hdiv0, Real.sq_sqrt h1m]; ring
          ext i; fin_cases i
          · change a * (a * v 0 + σ * v 1) + σ * (σ * v 0 - a * v 1) = v 0
            calc a * (a * v 0 + σ * v 1) + σ * (σ * v 0 - a * v 1)
                = (a ^ 2 + σ ^ 2) * v 0 := by ring
              _ = v 0 := by rw [hsum, one_mul]
          · change σ * (a * v 0 + σ * v 1) - a * (σ * v 0 - a * v 1) = v 1
            calc σ * (a * v 0 + σ * v 1) - a * (σ * v 0 - a * v 1)
                = (a ^ 2 + σ ^ 2) * v 1 := by ring
              _ = v 1 := by rw [hsum, one_mul]
        right_inv := fun w ↦ by
          have hsum : a ^ 2 + σ ^ 2 = 1 := by
            dsimp only [a, σ]; rw [Real.sq_sqrt hdiv0, Real.sq_sqrt h1m]; ring
          ext i; fin_cases i
          · change a * (a * w 0 + σ * w 1) + σ * (σ * w 0 - a * w 1) = w 0
            calc a * (a * w 0 + σ * w 1) + σ * (σ * w 0 - a * w 1)
                = (a ^ 2 + σ ^ 2) * w 0 := by ring
              _ = w 0 := by rw [hsum, one_mul]
          · change σ * (a * w 0 + σ * w 1) - a * (σ * w 0 - a * w 1) = w 1
            calc σ * (a * w 0 + σ * w 1) - a * (σ * w 0 - a * w 1)
                = (a ^ 2 + σ ^ 2) * w 1 := by ring
              _ = w 1 := by rw [hsum, one_mul]
        norm_map' := hr_norm }
    let toPi2 : ℝ × ℝ → (Fin 2 → ℝ) := fun p i ↦ if i = 0 then p.1 else p.2
    have htoPi2_meas : Measurable toPi2 :=
      measurable_pi_iff.mpr fun i ↦ by
        dsimp only [toPi2]; split_ifs <;> [exact measurable_fst; exact measurable_snd]
    let toE2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ∘ toPi2
    let fromE2 : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
    have htoE2_meas : Measurable toE2 := (WithLp.measurable_toLp 2 _).comp htoPi2_meas
    have hfromE2_meas : Measurable fromE2 :=
      ((measurable_pi_apply (0 : Fin 2)).comp (WithLp.measurable_ofLp 2 _)).prodMk
        ((measurable_pi_apply (1 : Fin 2)).comp (WithLp.measurable_ofLp 2 _))
    have htoE2_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map toE2 =
        stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
      rw [← map_pi_eq_stdGaussian]
      have hpi2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map toPi2 =
          Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) := by
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply htoPi2_meas (MeasurableSet.univ_pi hs)]
        have hpre : toPi2 ⁻¹' Set.pi Set.univ s = s 0 ×ˢ s 1 := by
          ext ⟨z₁, z₂⟩
          simp [toPi2, Fin.forall_fin_two]
        rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
      rw [← hpi2, Measure.map_map (WithLp.measurable_toLp 2 _) htoPi2_meas]
    have hfrom_to : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fromE2 ∘ toE2) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      have hid : fromE2 ∘ toE2 = id := by ext ⟨z₁, z₂⟩ <;> rfl
      rw [hid, Measure.map_id]
    have hrot_eq : rot = fromE2 ∘ R ∘ toE2 := by
      ext ⟨z₁, z₂⟩ <;> rfl
    rw [hrot_eq, ← Measure.map_map hfromE2_meas (R.continuous.measurable.comp htoE2_meas),
      ← Measure.map_map R.continuous.measurable htoE2_meas, htoE2_law, stdGaussian_map R,
      ← htoE2_law, Measure.map_map hfromE2_meas htoE2_meas, hfrom_to]
  have hshift_w₂ : (awgnSingleKernel h₂ x).prod (gaussianReal 0 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (Prod.map (fun w₁ ↦ Real.sqrt h₂ * x + w₁) id) := by
    rw [awgnSingleKernel_apply,
      show gaussianReal (Real.sqrt h₂ * x) 1 =
        (gaussianReal 0 1).map (fun w₁ ↦ Real.sqrt h₂ * x + w₁) by
        rw [gaussianReal_map_const_add, zero_add],
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  rw [hshift_w₂, Measure.map_map (by fun_prop) (by fun_prop),
    ← hrot_law, Measure.map_map (by fun_prop) hrot_meas, correlatedHbgbcKernel_apply]
  change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map _) = _
  congr 1
  ext ⟨z₁, z₂⟩ : 1
  have hsum : a ^ 2 + σ ^ 2 = 1 := by
    dsimp only [a, σ]; rw [Real.sq_sqrt hdiv0, Real.sq_sqrt h1m]; ring
  have hah₂ : a * Real.sqrt h₂ = Real.sqrt h₁ := by
    dsimp only [a]
    rw [Real.sqrt_div hh₁, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hh₂).ne']
  refine Prod.ext ?_ ?_
  · dsimp only [Function.comp_apply, Prod.map_apply, id_eq, rot, a, σ]
    calc Real.sqrt h₁ * x + z₁
        = (a * Real.sqrt h₂) * x + (a ^ 2 + σ ^ 2) * z₁ := by rw [hah₂, hsum]; ring
      _ = Real.sqrt (h₁ / h₂) * (Real.sqrt h₂ * x + (a * z₁ + σ * z₂)) +
            Real.sqrt (1 - h₁ / h₂) * (σ * z₁ - a * z₂) := by
          dsimp only [a, σ]; ring
  · dsimp only [Function.comp_apply, Prod.map_apply, id_eq, rot, a, σ]
    rw [rhoOpt_def, Real.sq_sqrt hdiv0]
    ring

/-- Effective single-letter gain profile of the cooperative Sato channel at
$\rho_1 = \sqrt{h_1 / h_2}$: gain `h₂` on coordinates `i < n₂`, and gain `h₁` on coordinates
`i ≥ n₂` (`\eqref{eq:id_het_bl}`, `main.tex:394`). -/
@[expose] def coopGainProfile (h₁ h₂ : ℝ) {n₁ : ℕ} (n₂ : ℕ) (i : Fin n₁) : ℝ :=
  if (i : ℕ) < n₂ then h₂ else h₁

/-- Defining formula for `coopGainProfile`. -/
theorem coopGainProfile_def (h₁ h₂ : ℝ) {n₁ : ℕ} (n₂ : ℕ) (i : Fin n₁) :
    coopGainProfile h₁ h₂ n₂ i = if (i : ℕ) < n₂ then h₂ else h₁ := rfl

/-- Cooperative effective `n₁`-symbol channel kernel on `EuclideanSpace ℝ (Fin n₁)`: independent
coordinates `Ỹ_i ~ N(√(coopGainProfile h₁ h₂ n₂ i) * x_i, 1)`. -/
@[expose] def coopEffectiveKernel (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₁)) :=
  (kernelPi fun i : Fin n₁ ↦
    (awgnSingleKernel (coopGainProfile h₁ h₂ n₂ i)).comap
      (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x i)
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
    (WithLp.toLp 2)

/-- Defining formula for `coopEffectiveKernel`. -/
theorem coopEffectiveKernel_def (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) :
    coopEffectiveKernel h₁ h₂ n₁ n₂ =
      (kernelPi fun i : Fin n₁ ↦
        (awgnSingleKernel (coopGainProfile h₁ h₂ n₂ i)).comap
          (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
        (WithLp.toLp 2) := rfl

/-- `coopEffectiveKernel h₁ h₂ n₁ n₂` is a Markov kernel. -/
instance instIsMarkovKernelCoopEffectiveKernel (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) :
    IsMarkovKernel (coopEffectiveKernel h₁ h₂ n₁ n₂) := by
  rw [coopEffectiveKernel]
  exact Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 2 _)

/-- Sufficient-statistic factorization: at $\rho_1 = \sqrt{h_1 / h_2}$ ($0 \le h_1 < h_2$), the
joint output of `hbChannelKernel (correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂)) n₁ n₂ hn x` is the
pushforward of
`(coopEffectiveKernel h₁ h₂ n₁ n₂ x).prod (Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1)`
along an `x`-independent measurable map. -/
theorem hbChannelKernel_rhoOpt_eq_map_coopEffectiveKernel {h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (h12 : h₁ < h₂)
    {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) :
    ∃ Φ : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) →
        EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
      Measurable Φ ∧
      ∀ x : EuclideanSpace ℝ (Fin n₁),
        hbChannelKernel (correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂)) n₁ n₂ hn x =
          ((coopEffectiveKernel h₁ h₂ n₁ n₂ x).prod
            (Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1)).map Φ := by
  let a : ℝ := Real.sqrt (h₁ / h₂)
  let σ : ℝ := Real.sqrt (1 - h₁ / h₂)
  let Φ : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) :=
    fun q ↦
      (WithLp.toLp 2 (fun i : Fin n₁ ↦
        if (i : ℕ) < n₂ then a * q.1 i + σ * q.2 i else q.1 i),
       WithLp.toLp 2 (fun j : Fin n₂ ↦ q.1 (Fin.castLE hn j)))
  have hΦ_meas : Measurable Φ := by
    refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)).prodMk
      ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _)).comp
          measurable_fst))
    by_cases hi : (i : ℕ) < n₂
    · simp only [hi, ↓reduceIte]
      exact (measurable_const.mul
        (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    · simp only [hi, ↓reduceIte]
      exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp measurable_fst
  refine ⟨Φ, hΦ_meas, fun x ↦ ?_⟩
  let V := correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂)
  have hSM := sameMarginals_correlatedHbgbcKernel (h₁ := h₁) (h₂ := h₂) (ρ := rhoOpt h₁ h₂)
    (by
      rcases hRho_rhoOpt hh₁ hh₂ h12 with ⟨h0, h1, _⟩
      exact abs_le.mpr ⟨by linarith, h1.le⟩)
  have hfst_V : ∀ u : ℝ, (V u).map Prod.fst = awgnSingleKernel h₁ u := fun u ↦ by
    rw [← Kernel.map_apply _ measurable_fst,
      (sameMarginals_def V _).mp hSM |>.1, hbgbcSingleKernel_map_fst]
  let ψ : Fin n₁ → ℝ × ℝ → ℝ × ℝ := fun i p ↦
    if (i : ℕ) < n₂ then (a * p.1 + σ * p.2, p.1) else (p.1, 0)
  have hψ_meas : ∀ i, Measurable (ψ i) := fun i ↦ by
    dsimp only [ψ]
    split_ifs <;> fun_prop
  let π : Fin n₁ → ℝ × ℝ → ℝ × ℝ := fun i p ↦
    if (i : ℕ) < n₂ then p else (p.1, 0)
  have hπ_meas : ∀ i, Measurable (π i) := fun i ↦ by
    dsimp only [π]; split_ifs <;> fun_prop
  have hV_π : ∀ i : Fin n₁, (V (x i)).map (π i) =
      ((awgnSingleKernel (coopGainProfile h₁ h₂ n₂ i) (x i)).prod
        (gaussianReal 0 1)).map (ψ i) := fun i ↦ by
    by_cases hi : (i : ℕ) < n₂
    · have hpi_id : π i = id := funext fun p ↦ by simp [π, hi]
      have hψ_eq : ψ i = fun p : ℝ × ℝ ↦ (a * p.1 + σ * p.2, p.1) :=
        funext fun p ↦ by simp [ψ, hi]
      have hcg : coopGainProfile h₁ h₂ n₂ i = h₂ := by simp [coopGainProfile_def, hi]
      rw [hpi_id, hψ_eq, hcg, Measure.map_id]
      exact correlatedHbgbcKernel_rhoOpt_eq_comp hh₁ hh₂ h12 (x i)
    · have hpi_eq : π i = fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ)) :=
        funext fun p ↦ by simp [π, hi]
      have hψ_eq : ψ i = fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ)) :=
        funext fun p ↦ by simp [ψ, hi]
      have hcg : coopGainProfile h₁ h₂ n₂ i = h₁ := by simp [coopGainProfile_def, hi]
      rw [hpi_eq, hψ_eq, hcg]
      have hm1 : (V (x i)).map (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ))) =
          ((V (x i)).map Prod.fst).map (fun u : ℝ ↦ (u, (0 : ℝ))) := by
        rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
      have hm2 : ((awgnSingleKernel h₁ (x i)).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ))) =
          (((awgnSingleKernel h₁ (x i)).prod (gaussianReal 0 1)).map Prod.fst).map
            (fun u : ℝ ↦ (u, (0 : ℝ))) := by
        rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
      have hfst_prod :
          ((awgnSingleKernel h₁ (x i)).prod (gaussianReal 0 1)).map Prod.fst =
            awgnSingleKernel h₁ (x i) := Measure.fst_prod
      rw [hm1, hm2, hfst_V (x i), hfst_prod]
  let μ₁ : Fin n₁ → Measure ℝ :=
    fun i ↦ awgnSingleKernel (coopGainProfile h₁ h₂ n₂ i) (x i)
  let μ₂ : Fin n₁ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hpi_zip : Measure.pi (fun i : Fin n₁ ↦ (μ₁ i).prod (μ₂ i)) =
      ((Measure.pi μ₁).prod (Measure.pi μ₂)).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n₁)).symm := by
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n₁) μ₁ μ₂
    exact hmp.symm.map_eq.symm
  have hcoop_law : (coopEffectiveKernel h₁ h₂ n₁ n₂ x).prod (Measure.pi μ₂) =
      ((Measure.pi μ₁).prod (Measure.pi μ₂)).map (Prod.map (WithLp.toLp 2) id) := by
    rw [coopEffectiveKernel, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply,
      ← Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) measurable_id, Measure.map_id]
    rfl
  let projHB : (Fin n₁ → ℝ × ℝ) → EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) :=
    fun ω ↦
      (WithLp.toLp 2 fun i : Fin n₁ ↦ (ω i).1,
       WithLp.toLp 2 fun j : Fin n₂ ↦ (ω (Fin.castLE hn j)).2)
  have hproj_meas : Measurable projHB :=
    ((WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))).prodMk
      ((WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun j ↦
          measurable_snd.comp (measurable_pi_apply (Fin.castLE hn j))))
  have hproj_π : projHB ∘ (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ π i (ω i)) = projHB := by
    ext ω : 1
    refine Prod.ext ?_ ?_
    · ext i
      dsimp only [Function.comp_apply, projHB, π]
      split_ifs <;> rfl
    · ext j
      dsimp only [Function.comp_apply, projHB, π]
      simp
  rw [hbChannelKernel_def, Kernel.map_apply _ hproj_meas, kernelPi_apply]
  change (Measure.pi fun i : Fin n₁ ↦ V (x i)).map projHB = _
  have hpi_π : (Measure.pi fun i : Fin n₁ ↦ V (x i)).map
      (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ π i (ω i)) =
      (Measure.pi fun i : Fin n₁ ↦ (μ₁ i).prod (μ₂ i)).map
        (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ ψ i (ω i)) := by
    rw [Measure.pi_map_pi (fun i ↦ (hπ_meas i).aemeasurable),
      Measure.pi_map_pi (fun i ↦ (hψ_meas i).aemeasurable)]
    exact congrArg Measure.pi (funext hV_π)
  have hπ_fun : Measurable (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ π i (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ (hπ_meas i).comp (measurable_pi_apply i)
  have hψ_fun : Measurable (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ ψ i (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ (hψ_meas i).comp (measurable_pi_apply i)
  have hlhs_map : (Measure.pi fun i : Fin n₁ ↦ V (x i)).map projHB =
      ((Measure.pi fun i : Fin n₁ ↦ V (x i)).map
        (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ π i (ω i))).map projHB := by
    rw [Measure.map_map hproj_meas hπ_fun, hproj_π]
  rw [hlhs_map, hpi_π, hpi_zip, Measure.map_map hproj_meas hψ_fun,
    Measure.map_map (hproj_meas.comp hψ_fun)
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n₁)).symm.measurable,
    hcoop_law, Measure.map_map hΦ_meas (by fun_prop)]
  refine congrArg (fun f ↦ ((Measure.pi μ₁).prod (Measure.pi μ₂)).map f) ?_
  ext ⟨y_raw, w_raw⟩ : 1
  refine Prod.ext ?_ ?_
  · ext i
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, projHB, ψ, Φ,
      MeasurableEquiv.arrowProdEquivProdArrow]
    by_cases hi : (i : ℕ) < n₂ <;> simp [hi]
  · ext j
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, projHB, ψ, Φ,
      MeasurableEquiv.arrowProdEquivProdArrow]
    simp

/-! ### Cooperative effective densities and reference measure -/

/-- Product density of `coopEffectiveKernel h₁ h₂ n₁ n₂ x` w.r.t. `blockVolume n₁`. -/
@[expose] def coopEffectiveDensity (h₁ h₂ : ℝ) (n₁ n₂ : ℕ)
    (x y : EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ∏ i : Fin n₁, awgnDensity (coopGainProfile h₁ h₂ n₂ i) (x i) (y i)

/-- Product Gaussian reference density for `coopEffectiveKernel h₁ h₂ n₁ n₂` at power `P`
(`\eqref{eq:id_het_bl}`). -/
@[expose] def coopEffectiveRefDensity (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) (P : ℝ)
    (y : EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ∏ i : Fin n₁, awgnRefDensity (coopGainProfile h₁ h₂ n₂ i) P (y i)

/-- Product Gaussian reference measure for `coopEffectiveKernel h₁ h₂ n₁ n₂` at power `P`. -/
@[expose] def coopEffectiveRefMeasure (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) (P : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n₁)) :=
  (Measure.pi fun i : Fin n₁ ↦
    gaussianReal 0 (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P))).map
    (WithLp.toLp 2)

/-- `coopEffectiveRefMeasure h₁ h₂ n₁ n₂ P` is a probability measure. -/
instance instIsProbabilityMeasureCoopEffectiveRefMeasure (h₁ h₂ : ℝ) (n₁ n₂ : ℕ) (P : ℝ) :
    IsProbabilityMeasure (coopEffectiveRefMeasure h₁ h₂ n₁ n₂ P) := by
  rw [coopEffectiveRefMeasure]
  have : AEMeasurable (WithLp.toLp 2 : (Fin n₁ → ℝ) → EuclideanSpace ℝ (Fin n₁))
      (Measure.pi fun i : Fin n₁ ↦
        gaussianReal 0 (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P))) :=
    (WithLp.measurable_toLp 2 _).aemeasurable
  infer_instance

private lemma coop_measurePi_withDensity_fin :
    ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i))) →
      Measure.pi (fun i : Fin n ↦ (volume : Measure ℝ).withDensity (f i)) =
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
          fun w : Fin n → ℝ ↦ ∏ i : Fin n, f i (w i)
  | 0, f, _, _ => by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp
  | n + 1, f, hf, hσ => by
      refine Measure.pi_eq fun s hs ↦ ?_
      have hrect : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
      rw [withDensity_apply _ hrect]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0
      have hprod_lint : ∫⁻ p in s 0 ×ˢ Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
          f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) =
          (∫⁻ y₀ in s 0, f 0 y₀) *
            ∫⁻ w in Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
              ∏ i : Fin n, f (Fin.succ i) (w i)
              ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
        rw [← Measure.prod_restrict]
        exact lintegral_prod_mul (hf 0).aemeasurable
          (Finset.measurable_fun_prod Finset.univ fun i _ ↦
            (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable
      have hpre : e.symm ⁻¹' Set.pi Set.univ s =
          s 0 ×ˢ Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)) := by
        ext ⟨y₀, w⟩
        simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h (Fin.succ i)⟩,
          fun ⟨h0, hw⟩ i ↦ Fin.cases (by simpa using h0) (fun j ↦ by simpa using hw j) i⟩
      have hih := coop_measurePi_withDensity_fin n (fun i ↦ f (Fin.succ i))
        (fun i ↦ hf (Fin.succ i)) (fun i ↦ hσ (Fin.succ i))
      have hih_eval := congrFun (congrArg DFunLike.coe hih)
        (Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)))
      rw [withDensity_apply _ (MeasurableSet.univ_pi fun i ↦ hs (Fin.succ i)),
        Measure.pi_pi (fun i : Fin n ↦ (volume : Measure ℝ).withDensity (f (Fin.succ i)))
          (fun i : Fin n ↦ s (Fin.succ i))] at hih_eval
      have heq_fn : (fun p : ℝ × (Fin n → ℝ) ↦ ∏ i : Fin (n + 1), f i (e.symm p i)) =
          fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i) := by
        ext ⟨y₀, w⟩
        rw [Fin.prod_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← hpre] at hprod_lint
      symm
      calc ∏ i : Fin (n + 1), (volume.withDensity (f i)) (s i)
          = (volume.withDensity (f 0)) (s 0) *
              ∏ i : Fin n, (volume.withDensity (f (Fin.succ i))) (s (Fin.succ i)) :=
            Fin.prod_univ_succ _
        _ = (∫⁻ y₀ in s 0, f 0 y₀) *
              ∫⁻ w in Set.pi Set.univ (fun i : Fin n ↦ s (Fin.succ i)),
                ∏ i : Fin n, f (Fin.succ i) (w i)
                ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
            rw [withDensity_apply _ (hs 0), hih_eval]
        _ = ∫⁻ p in e.symm ⁻¹' Set.pi Set.univ s,
              ∏ i : Fin (n + 1), f i (e.symm p i)
              ∂((volume : Measure ℝ).prod
                (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) := by
            rw [← hprod_lint, heq_fn]
        _ = ∫⁻ w in Set.pi Set.univ s, ∏ i : Fin (n + 1), f i (w i)
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) := by
            have hmp_s : (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) =
                ((volume : Measure ℝ).prod
                  (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))).map e.symm :=
              (hmp.symm e).map_eq.symm
            rw [hmp_s, Measure.restrict_map e.symm.measurable hrect,
              lintegral_map (f := fun w : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), f i (w i))
                (Finset.measurable_fun_prod Finset.univ fun i _ ↦
                  (hf i).comp (measurable_pi_apply i))
                e.symm.measurable]

/-- `coopEffectiveKernel` has density `coopEffectiveDensity` w.r.t. `blockVolume n₁`. -/
theorem coopEffectiveKernel_eq_withDensity (h₁ h₂ : ℝ) (n₁ n₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin n₁)) :
    coopEffectiveKernel h₁ h₂ n₁ n₂ x =
      (blockVolume n₁).withDensity fun y ↦
        ENNReal.ofReal (coopEffectiveDensity h₁ h₂ n₁ n₂ x y) := by
  have h_each : ∀ i : Fin n₁,
      (awgnSingleKernel (coopGainProfile h₁ h₂ n₂ i)).comap
        (fun x' : EuclideanSpace ℝ (Fin n₁) ↦ x' i)
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x =
      (volume : Measure ℝ).withDensity
        fun yᵢ ↦ ENNReal.ofReal (awgnDensity (coopGainProfile h₁ h₂ n₂ i) (x i) yᵢ) := fun i ↦ by
    rw [Kernel.comap_apply, awgnSingleKernel_apply,
      gaussianReal_of_var_ne_zero _ one_ne_zero]
    refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
    simp [gaussianPDF_def, awgnDensity_def]
  have hσ_each : ∀ i : Fin n₁,
      SigmaFinite ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal
          (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i) 1 yᵢ)) := fun i ↦ by
    have heq : ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal
          (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i) 1 yᵢ)) =
        gaussianReal (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i) 1 := by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
      refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
      simp [gaussianPDF_def]
    rw [heq]; infer_instance
  rw [coopEffectiveKernel, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply]
  simp_rw [h_each]
  have hpi : (Measure.pi fun i : Fin n₁ ↦
      (volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (awgnDensity (coopGainProfile h₁ h₂ n₂ i) (x i) yᵢ)) =
      (Measure.pi fun _ : Fin n₁ ↦ (volume : Measure ℝ)).withDensity
        fun w : Fin n₁ → ℝ ↦
          ENNReal.ofReal (∏ i : Fin n₁, awgnDensity (coopGainProfile h₁ h₂ n₂ i) (x i) (w i)) := by
    simp_rw [awgnDensity_def]
    rw [coop_measurePi_withDensity_fin n₁
      (fun i yᵢ ↦ ENNReal.ofReal (gaussianPDFReal
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i) 1 yᵢ))
      (fun i ↦ ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _))
      hσ_each]
    refine withDensity_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [hpi]
  ext s hs
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hs,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hs),
    withDensity_apply _ hs, blockVolume_def,
    Measure.restrict_map (WithLp.measurable_toLp 2 _) hs,
    lintegral_map
      (f := fun y : EuclideanSpace ℝ (Fin n₁) ↦
        ENNReal.ofReal (coopEffectiveDensity h₁ h₂ n₁ n₂ x y))
      (ENNReal.measurable_ofReal.comp
        (Finset.measurable_fun_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))))
      (WithLp.measurable_toLp 2 _)]
  rfl

/-- `coopEffectiveRefMeasure` has density `coopEffectiveRefDensity` w.r.t. `blockVolume n₁`. -/
theorem coopEffectiveRefMeasure_eq_withDensity {h₁ h₂ P : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P) (n₁ n₂ : ℕ) :
    coopEffectiveRefMeasure h₁ h₂ n₁ n₂ P =
      (blockVolume n₁).withDensity fun y ↦
        ENNReal.ofReal (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P y) := by
  have hg_nn : ∀ i : Fin n₁, 0 ≤ coopGainProfile h₁ h₂ n₂ i := fun i ↦ by
    dsimp only [coopGainProfile]; split_ifs <;> assumption
  have hv_ne : ∀ i : Fin n₁,
      Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P) ≠ 0 := fun i ↦ by
    have : 0 < 1 + coopGainProfile h₁ h₂ n₂ i * P := by
      have := mul_nonneg (hg_nn i) hP; linarith
    exact (Real.toNNReal_pos.mpr this).ne'
  have h_each : ∀ i : Fin n₁,
      gaussianReal 0 (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P)) =
      (volume : Measure ℝ).withDensity
        fun yᵢ ↦ ENNReal.ofReal (awgnRefDensity (coopGainProfile h₁ h₂ n₂ i) P yᵢ) := fun i ↦ by
    rw [gaussianReal_of_var_ne_zero _ (hv_ne i)]
    refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
    simp [gaussianPDF_def, awgnRefDensity_def]
  have hσ_each : ∀ i : Fin n₁,
      SigmaFinite ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal 0
          (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P)) yᵢ)) := fun i ↦ by
    have heq : ((volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (gaussianPDFReal 0
          (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P)) yᵢ)) =
        gaussianReal 0 (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P)) := by
      rw [gaussianReal_of_var_ne_zero _ (hv_ne i)]
      refine withDensity_congr_ae (Eventually.of_forall fun yᵢ ↦ ?_)
      simp [gaussianPDF_def]
    rw [heq]; infer_instance
  rw [coopEffectiveRefMeasure]
  simp_rw [h_each]
  have hpi : (Measure.pi fun i : Fin n₁ ↦
      (volume : Measure ℝ).withDensity fun yᵢ ↦
        ENNReal.ofReal (awgnRefDensity (coopGainProfile h₁ h₂ n₂ i) P yᵢ)) =
      (Measure.pi fun _ : Fin n₁ ↦ (volume : Measure ℝ)).withDensity
        fun w : Fin n₁ → ℝ ↦
          ENNReal.ofReal (∏ i : Fin n₁, awgnRefDensity (coopGainProfile h₁ h₂ n₂ i) P (w i)) := by
    simp_rw [awgnRefDensity_def]
    rw [coop_measurePi_withDensity_fin n₁
      (fun i yᵢ ↦ ENNReal.ofReal (gaussianPDFReal 0
        (Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P)) yᵢ))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal _ _))
      hσ_each]
    refine withDensity_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [hpi]
  ext s hs
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hs,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hs),
    withDensity_apply _ hs, blockVolume_def,
    Measure.restrict_map (WithLp.measurable_toLp 2 _) hs,
    lintegral_map
      (f := fun y : EuclideanSpace ℝ (Fin n₁) ↦
        ENNReal.ofReal (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P y))
      (ENNReal.measurable_ofReal.comp
        (Finset.measurable_fun_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))))
      (WithLp.measurable_toLp 2 _)]
  rfl

/-- Additive coordinate decomposition of the cooperative modified information density
(`\eqref{eq:id_het_bl}`). -/
theorem coopEffective_infoDensity_eq_sum {h₁ h₂ P : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P) (n₁ n₂ : ℕ)
    (x y : EuclideanSpace ℝ (Fin n₁)) :
    infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
      (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y =
      ∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (x i) (y i) := by
  have hg_nn : ∀ i : Fin n₁, 0 ≤ coopGainProfile h₁ h₂ n₂ i := fun i ↦ by
    dsimp only [coopGainProfile]; split_ifs <;> assumption
  have hv_ne : ∀ i : Fin n₁,
      Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P) ≠ 0 := fun i ↦ by
    have : 0 < 1 + coopGainProfile h₁ h₂ n₂ i * P := by
      have := mul_nonneg (hg_nn i) hP; linarith
    exact (Real.toNNReal_pos.mpr this).ne'
  rw [infoDensityBase2_def, coopEffectiveDensity, coopEffectiveRefDensity,
    ← Finset.prod_div_distrib]
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n₁)),
      awgnDensity (coopGainProfile h₁ h₂ n₂ i) (x i) (y i) /
        awgnRefDensity (coopGainProfile h₁ h₂ n₂ i) P (y i) ≠ 0 := fun i _ ↦
    (div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (gaussianPDFReal_pos _ _ _ (hv_ne i))).ne'
  rw [Real.logb_prod Finset.univ _ hpos]
  rfl

/-! ### Blockwise orthogonal amplitude equalization and Berry–Esseen outage bound -/

/-- Explicit Berry–Esseen constant for the heterogeneous cooperative Sato channel with blocklength
ratio `p ∈ (0, 1)`. -/
@[expose] def coopSatoOutageConst (h₁ h₂ p P : ℝ) : ℝ :=
  let B_x : ℝ := max (P / p) (P / (1 - p))
  27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + h₁ * P))) ^ 3 *
    (32 * (h₂ * B_x) ^ ((3 : ℝ) / 2) + 16 * h₂ ^ 3 * P ^ 3)) /
    (Real.sqrt (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) *
      (2 * h₁ ^ 2 * P ^ 2))) ^ 3

/-- Nonnegativity of `coopSatoOutageConst h₁ h₂ p P`. -/
theorem coopSatoOutageConst_nonneg {h₁ h₂ p P : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP : 0 ≤ P) :
    0 ≤ coopSatoOutageConst h₁ h₂ p P := by
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
    (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hBx : 0 ≤ max (P / p) (P / (1 - p)) := le_max_of_le_left (div_nonneg hP hp₀.le)
  dsimp only [coopSatoOutageConst]
  positivity

private lemma exists_blockwise_isometry_const_coord {n₁ n₂ : ℕ} (hn₂_pos : 0 < n₂)
    (hn_lt : n₂ < n₁) (x : EuclideanSpace ℝ (Fin n₁)) :
    ∃ (O : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₁))
      (u : EuclideanSpace ℝ (Fin n₁)),
      (∀ i : Fin n₁, (i : ℕ) < n₂ → u i ^ 2 = ‖prefixVec hn_lt.le x‖ ^ 2 / (n₂ : ℝ)) ∧
      (∀ i : Fin n₁, n₂ ≤ (i : ℕ) →
        u i ^ 2 = ‖suffixVec hn_lt.le x‖ ^ 2 / ((n₁ - n₂ : ℕ) : ℝ)) ∧
      (∑ i : Fin n₁, (if (i : ℕ) < n₂ then u i ^ 2 else 0) =
        ‖prefixVec hn_lt.le x‖ ^ 2) ∧
      (∑ i : Fin n₁, (if (i : ℕ) < n₂ then 0 else u i ^ 2) =
        ‖suffixVec hn_lt.le x‖ ^ 2) ∧
      ∀ (h₁ h₂ P : ℝ), 0 ≤ h₁ → 0 ≤ h₂ → 0 ≤ P →
        ∀ z : EuclideanSpace ℝ (Fin n₁),
          (∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (x i)
            (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + z i)) =
          ∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (u i)
            (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * u i + (O z) i) := by
  have hn : n₂ ≤ n₁ := hn_lt.le
  have hdiff_pos : 0 < n₁ - n₂ := Nat.sub_pos_of_lt hn_lt
  rcases exists_linearIsometryEquiv_const_coord hn₂_pos (prefixVec hn x) with
    ⟨O₁, u₁, hO₁x, hu₁_coord⟩
  rcases exists_linearIsometryEquiv_const_coord hdiff_pos (suffixVec hn x) with
    ⟨O₂, u₂, hO₂x, hu₂_coord⟩
  let joinVec : EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin (n₁ - n₂)) →
      EuclideanSpace ℝ (Fin n₁) :=
    fun v₁ v₂ ↦ WithLp.toLp 2 fun i : Fin n₁ ↦
      if hi : (i : ℕ) < n₂ then v₁ ⟨i.1, hi⟩ else v₂ ⟨i.1 - n₂, by omega⟩
  have hsplit_sum : ∀ f : Fin n₁ → ℝ,
      ∑ i : Fin n₁, f i =
        (∑ j : Fin n₂, f (Fin.castLE hn j)) + ∑ k : Fin (n₁ - n₂), f ⟨n₂ + k.1, by omega⟩ := by
    intro f
    let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    rw [← Fintype.sum_equiv fEquiv (fun s ↦ f (fEquiv s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
  have hjoin_pref : ∀ v₁ v₂ (j : Fin n₂), joinVec v₁ v₂ (Fin.castLE hn j) = v₁ j := fun v₁ v₂ j ↦ by
    dsimp only [joinVec]; simp
  have hjoin_suff : ∀ v₁ v₂ (k : Fin (n₁ - n₂)),
      joinVec v₁ v₂ ⟨n₂ + k.1, by omega⟩ = v₂ k := fun v₁ v₂ k ↦ by
    have hk : ¬ (n₂ + k.1 < n₂) := by omega
    change (if hi : n₂ + k.1 < n₂ then v₁ ⟨n₂ + k.1, hi⟩
      else v₂ ⟨(n₂ + k.1) - n₂, by omega⟩) = v₂ k
    rw [dite_eq_right hk]
    exact congrArg (fun idx : Fin (n₁ - n₂) ↦ v₂ idx) (Fin.ext (by dsimp; omega))
  let oFun : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) :=
    fun v ↦ joinVec (O₁ (prefixVec hn v)) (O₂ (suffixVec hn v))
  let oInv : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) :=
    fun v ↦ joinVec (O₁.symm (prefixVec hn v)) (O₂.symm (suffixVec hn v))
  have hpref_join : ∀ v₁ v₂, prefixVec hn (joinVec v₁ v₂) = v₁ := fun v₁ v₂ ↦ by
    ext j; exact hjoin_pref v₁ v₂ j
  have hsuff_join : ∀ v₁ v₂, suffixVec hn (joinVec v₁ v₂) = v₂ := fun v₁ v₂ ↦ by
    ext k; exact hjoin_suff v₁ v₂ k
  have hjoin_split : ∀ v : EuclideanSpace ℝ (Fin n₁),
      joinVec (prefixVec hn v) (suffixVec hn v) = v := fun v ↦ by
    ext i
    by_cases hi : (i : ℕ) < n₂
    · dsimp only [joinVec, prefixVec]; simp [hi]
    · change (if hi' : (i : ℕ) < n₂ then v (Fin.castLE hn ⟨i.1, hi'⟩)
        else v ⟨n₂ + (i.1 - n₂), by omega⟩) = v i
      rw [dite_eq_right hi]
      exact congrArg (fun idx : Fin n₁ ↦ v idx) (Fin.ext (by dsimp; omega))
  have ho_norm : ∀ v : EuclideanSpace ℝ (Fin n₁), ‖oFun v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖oFun v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_prefixVec_add_suffixVec hn (oFun v),
        norm_sq_eq_prefixVec_add_suffixVec hn v]
      dsimp only [oFun]
      rw [hpref_join, hsuff_join, O₁.norm_map, O₂.norm_map]
    nlinarith [norm_nonneg (oFun v), norm_nonneg v]
  let O : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₁) :=
    { toFun := oFun
      invFun := oInv
      map_add' := fun v w ↦ by
        have hp : prefixVec hn (v + w) = prefixVec hn v + prefixVec hn w := by ext j; rfl
        have hs : suffixVec hn (v + w) = suffixVec hn v + suffixVec hn w := by ext k; rfl
        dsimp only [oFun]
        rw [hp, hs, map_add, map_add]
        ext i
        dsimp only [joinVec]
        by_cases hi : (i : ℕ) < n₂ <;> simp [hi]
      map_smul' := fun c v ↦ by
        have hp : prefixVec hn (c • v) = c • prefixVec hn v := by ext j; rfl
        have hs : suffixVec hn (c • v) = c • suffixVec hn v := by ext k; rfl
        dsimp only [oFun]
        rw [hp, hs, map_smul, map_smul]
        ext i
        dsimp only [joinVec]
        by_cases hi : (i : ℕ) < n₂ <;> simp [hi]
      left_inv := fun v ↦ by
        dsimp only [oFun, oInv]
        rw [hpref_join, hsuff_join, O₁.symm_apply_apply, O₂.symm_apply_apply, hjoin_split]
      right_inv := fun v ↦ by
        dsimp only [oFun, oInv]
        rw [hpref_join, hsuff_join, O₁.apply_symm_apply, O₂.apply_symm_apply, hjoin_split]
      norm_map' := ho_norm }
  let u : EuclideanSpace ℝ (Fin n₁) := joinVec u₁ u₂
  have hOx : O x = u := by
    change oFun x = joinVec u₁ u₂
    dsimp only [oFun]
    rw [hO₁x, hO₂x]
  refine ⟨O, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hui : u i = u₁ ⟨i.1, hi⟩ := by dsimp only [u, joinVec]; simp [hi]
    rw [hui, hu₁_coord]
  · intro i hi
    have hnot : ¬ ((i : ℕ) < n₂) := not_lt.mpr hi
    have hui : u i = u₂ ⟨i.1 - n₂, by omega⟩ := by dsimp only [u, joinVec]; simp [hnot]
    rw [hui, hu₂_coord]
  · rw [hsplit_sum]
    have h1 : (∑ j : Fin n₂,
        (if ((Fin.castLE hn j : Fin n₁) : ℕ) < n₂ then u (Fin.castLE hn j) ^ 2 else 0)) =
        ‖prefixVec hn x‖ ^ 2 := by
      have heq : ∀ j : Fin n₂,
          (if ((Fin.castLE hn j : Fin n₁) : ℕ) < n₂ then u (Fin.castLE hn j) ^ 2 else 0) =
          u₁ j ^ 2 := fun j ↦ by
        simp [j.isLt, u, hjoin_pref]
      simp_rw [heq, ← EuclideanSpace.real_norm_sq_eq, ← hO₁x, O₁.norm_map]
    have h2 : (∑ k : Fin (n₁ - n₂),
        (if ((⟨n₂ + k.1, by omega⟩ : Fin n₁) : ℕ) < n₂ then u ⟨n₂ + k.1, by omega⟩ ^ 2 else 0)) =
        0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : ¬ (n₂ + k.1 < n₂) := by omega
      simp [hk]
    linarith
  · rw [hsplit_sum]
    have h1 : (∑ j : Fin n₂,
        (if ((Fin.castLE hn j : Fin n₁) : ℕ) < n₂ then 0 else u (Fin.castLE hn j) ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ by simp [j.isLt]
    have h2 : (∑ k : Fin (n₁ - n₂),
        (if ((⟨n₂ + k.1, by omega⟩ : Fin n₁) : ℕ) < n₂ then 0 else u ⟨n₂ + k.1, by omega⟩ ^ 2)) =
        ‖suffixVec hn x‖ ^ 2 := by
      have heq : ∀ k : Fin (n₁ - n₂),
          (if ((⟨n₂ + k.1, by omega⟩ : Fin n₁) : ℕ) < n₂ then 0 else u ⟨n₂ + k.1, by omega⟩ ^ 2) =
          u₂ k ^ 2 := fun k ↦ by
        have hk : ¬ (n₂ + k.1 < n₂) := by omega
        simp [hk, u, hjoin_suff]
      simp_rw [heq, ← EuclideanSpace.real_norm_sq_eq, ← hO₂x, O₂.norm_map]
    linarith
  · intro h₁ h₂ P hh₁ hh₂ hP z
    rw [hsplit_sum, hsplit_sum]
    congr 1
    · have hg_pref : ∀ j : Fin n₂, coopGainProfile h₁ h₂ n₂ (Fin.castLE hn j) = h₂ := fun j ↦ by
        dsimp only [coopGainProfile]; simp [j.isLt]
      have hu_pref : ∀ j : Fin n₂, u (Fin.castLE hn j) = u₁ j := hjoin_pref u₁ u₂
      have hOz_pref : ∀ j : Fin n₂, (O z) (Fin.castLE hn j) = (O₁ (prefixVec hn z)) j :=
        hjoin_pref _ _
      simp_rw [hg_pref, hu_pref, hOz_pref, awgnSingleInfoDensity_eq hh₂ hP]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hx_pref : ∀ j : Fin n₂, x (Fin.castLE hn j) = prefixVec hn x j := fun _ ↦ rfl
      have hz_pref : ∀ j : Fin n₂, z (Fin.castLE hn j) = prefixVec hn z j := fun _ ↦ rfl
      simp_rw [hx_pref, hz_pref]
      have hn1 : ∑ j : Fin n₂, u₁ j ^ 2 = ∑ j : Fin n₂, (prefixVec hn x j) ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, ← hO₁x,
          O₁.norm_map]
      have hn2 : ∑ j : Fin n₂, (O₁ (prefixVec hn z) j) ^ 2 =
          ∑ j : Fin n₂, (prefixVec hn z j) ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, O₁.norm_map]
      have hinn : ∑ j : Fin n₂, u₁ j * (O₁ (prefixVec hn z) j) =
          ∑ j : Fin n₂, (prefixVec hn x j) * (prefixVec hn z j) := by
        have hi := O₁.inner_map_map (prefixVec hn x) (prefixVec hn z)
        rw [hO₁x, PiLp.inner_apply, PiLp.inner_apply] at hi
        simpa [mul_comm] using hi
      have h_a : ∑ j : Fin n₂, h₂ * u₁ j ^ 2 = ∑ j : Fin n₂, h₂ * (prefixVec hn x j) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hn1]
      have h_b : ∑ j : Fin n₂, 2 * Real.sqrt h₂ * u₁ j * O₁ (prefixVec hn z) j =
          ∑ j : Fin n₂, 2 * Real.sqrt h₂ * prefixVec hn x j * prefixVec hn z j := by
        have factor : ∀ (v w : EuclideanSpace ℝ (Fin n₂)),
            ∑ j : Fin n₂, 2 * Real.sqrt h₂ * v j * w j =
              (2 * Real.sqrt h₂) * ∑ j : Fin n₂, v j * w j :=
          fun v w ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [factor u₁ _, factor (prefixVec hn x) _, hinn]
      have h_c : ∑ j : Fin n₂, h₂ * P * (O₁ (prefixVec hn z) j) ^ 2 =
          ∑ j : Fin n₂, h₂ * P * (prefixVec hn z j) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hn2]
      rw [h_a, h_b, h_c]
    · have hg_suff : ∀ k : Fin (n₁ - n₂),
          coopGainProfile h₁ h₂ n₂ (⟨n₂ + k.1, by omega⟩ : Fin n₁) = h₁ := fun k ↦ by
        have hk : ¬ (n₂ + k.1 < n₂) := by omega
        dsimp only [coopGainProfile]; simp [hk]
      have hu_suff : ∀ k : Fin (n₁ - n₂), u ⟨n₂ + k.1, by omega⟩ = u₂ k := hjoin_suff u₁ u₂
      have hOz_suff : ∀ k : Fin (n₁ - n₂), (O z) ⟨n₂ + k.1, by omega⟩ = (O₂ (suffixVec hn z)) k :=
        hjoin_suff _ _
      simp_rw [hg_suff, hu_suff, hOz_suff, awgnSingleInfoDensity_eq hh₁ hP]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hx_suff : ∀ k : Fin (n₁ - n₂), x ⟨n₂ + k.1, by omega⟩ = suffixVec hn x k :=
        fun _ ↦ rfl
      have hz_suff : ∀ k : Fin (n₁ - n₂), z ⟨n₂ + k.1, by omega⟩ = suffixVec hn z k :=
        fun _ ↦ rfl
      simp_rw [hx_suff, hz_suff]
      have hn1 : ∑ k : Fin (n₁ - n₂), u₂ k ^ 2 = ∑ k : Fin (n₁ - n₂), (suffixVec hn x k) ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, ← hO₂x,
          O₂.norm_map]
      have hn2 : ∑ k : Fin (n₁ - n₂), (O₂ (suffixVec hn z) k) ^ 2 =
          ∑ k : Fin (n₁ - n₂), (suffixVec hn z k) ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, O₂.norm_map]
      have hinn : ∑ k : Fin (n₁ - n₂), u₂ k * (O₂ (suffixVec hn z) k) =
          ∑ k : Fin (n₁ - n₂), (suffixVec hn x k) * (suffixVec hn z k) := by
        have hi := O₂.inner_map_map (suffixVec hn x) (suffixVec hn z)
        rw [hO₂x, PiLp.inner_apply, PiLp.inner_apply] at hi
        simpa [mul_comm] using hi
      have h_a : ∑ k : Fin (n₁ - n₂), h₁ * u₂ k ^ 2 =
          ∑ k : Fin (n₁ - n₂), h₁ * (suffixVec hn x k) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hn1]
      have h_b : ∑ k : Fin (n₁ - n₂), 2 * Real.sqrt h₁ * u₂ k * O₂ (suffixVec hn z) k =
          ∑ k : Fin (n₁ - n₂), 2 * Real.sqrt h₁ * suffixVec hn x k * suffixVec hn z k := by
        have factor : ∀ (v w : EuclideanSpace ℝ (Fin (n₁ - n₂))),
            ∑ k : Fin (n₁ - n₂), 2 * Real.sqrt h₁ * v k * w k =
              (2 * Real.sqrt h₁) * ∑ k : Fin (n₁ - n₂), v k * w k :=
          fun v w ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [factor u₂ _, factor (suffixVec hn x) _, hinn]
      have h_c : ∑ k : Fin (n₁ - n₂), h₁ * P * (O₂ (suffixVec hn z) k) ^ 2 =
          ∑ k : Fin (n₁ - n₂), h₁ * P * (suffixVec hn z k) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hn2]
      rw [h_a, h_b, h_c]

/-- Outage tail lower bound for a codeword `x ∈ spcSet n₁ P` over `coopEffectiveKernel h₁ h₂ n₁ n₂`
when `0 < p < 1` and `(n₂ : ℝ) = p * (n₁ : ℝ)` (`\eqref{eq:converse_prob_lb}`, `main.tex:427`). -/
theorem coop_spc_outage_lower_bound {n₁ n₂ : ℕ} (hn₁_pos_nat : 0 < n₁) (hn : n₂ ≤ n₁)
    {h₁ h₂ p P : ℝ} (hh₁ : 0 < h₁) (h12 : h₁ < h₂) (hp₀ : 0 < p) (hp₁ : p < 1) (hP : 0 < P)
    (hnp : (n₂ : ℝ) = p * (n₁ : ℝ))
    {x : EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ spcSet n₁ P) (γ : ℝ) :
    let S₂ : ℝ := ‖suffixVec hn x‖ ^ 2
    let Δ_tot : ℝ := (n₁ : ℝ) * P - ‖x‖ ^ 2
    let μ_x : ℝ := (n₁ : ℝ) * satoCOpt h₁ h₂ p P + cRho2 h₁ h₂ P (rhoOpt h₁ h₂) * S₂ -
      (Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P))) * h₂ * Δ_tot
    let V_x : ℝ := (n₁ : ℝ) * vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) +
      vRho2 h₁ h₂ P (rhoOpt h₁ h₂) * S₂ -
      (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (4 * h₂)) * Δ_tot
    0 < V_x ∧
      (coopEffectiveKernel h₁ h₂ n₁ n₂ x).real
        {y | infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
          (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y ≤ Real.logb 2 γ} ≥
        gaussianQ ((μ_x - Real.logb 2 γ) / Real.sqrt V_x) -
          coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁ := by
  dsimp only
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos_nat
  have hh₂ : 0 < h₂ := hh₁.trans h12
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hn₂_pos_r : (0 : ℝ) < n₂ := by rw [hnp]; positivity
  have hn₂_lt_r : (n₂ : ℝ) < n₁ := by rw [hnp]; nlinarith
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mp hn₂_pos_r
  have hn_lt : n₂ < n₁ := Nat.cast_lt.mp hn₂_lt_r
  have hdiff_r : ((n₁ - n₂ : ℕ) : ℝ) = (1 - p) * (n₁ : ℝ) := by
    rw [Nat.cast_sub hn, hnp]; ring
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  let B_x : ℝ := max (P / p) (P / (1 - p))
  have hBx_pos : 0 < B_x := lt_max_of_lt_left (div_pos hP hp₀)
  let C₃ : ℝ := 4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + h₁ * P))) ^ 3 *
    (32 * (h₂ * B_x) ^ ((3 : ℝ) / 2) + 16 * h₂ ^ 3 * P ^ 3)
  let V₀ : ℝ := ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (2 * h₁ ^ 2 * P ^ 2)
  have hV₀_pos : 0 < V₀ := by dsimp only [V₀]; positivity
  rcases exists_blockwise_isometry_const_coord hn₂_pos hn_lt x with
    ⟨O, u, hu_pref, hu_suff, hsum_u_pref, hsum_u_suff, hsum_inv⟩
  have hx_norm : ‖x‖ ^ 2 ≤ (n₁ : ℝ) * P := mem_spcSet_iff.mp hx
  have hu_le : ∀ i : Fin n₁, u i ^ 2 ≤ B_x := fun i ↦ by
    by_cases hi : (i : ℕ) < n₂
    · rw [hu_pref i hi]
      have h1 : ‖prefixVec hn x‖ ^ 2 ≤ (n₁ : ℝ) * P :=
        (norm_sq_prefixVec_le hn x).trans hx_norm
      have h2 : ‖prefixVec hn x‖ ^ 2 / (n₂ : ℝ) ≤ P / p := by
        rw [hnp, div_le_iff₀ (mul_pos hp₀ hn₁_pos)]
        have : P / p * (p * (n₁ : ℝ)) = (n₁ : ℝ) * P := by field_simp [hp₀.ne']
        linarith
      exact h2.trans (le_max_left _ _)
    · rw [hu_suff i (not_lt.mp hi)]
      have h1 : ‖suffixVec hn x‖ ^ 2 ≤ (n₁ : ℝ) * P := by
        have hpart := norm_sq_eq_prefixVec_add_suffixVec hn x
        nlinarith [sq_nonneg ‖prefixVec hn x‖]
      have h2 : ‖suffixVec hn x‖ ^ 2 / ((n₁ - n₂ : ℕ) : ℝ) ≤ P / (1 - p) := by
        rw [hdiff_r, div_le_iff₀ (mul_pos h1p hn₁_pos)]
        have : P / (1 - p) * ((1 - p) * (n₁ : ℝ)) = (n₁ : ℝ) * P := by field_simp [h1p.ne']
        linarith
      exact h2.trans (le_max_right _ _)
  have hlaw_x : coopEffectiveKernel h₁ h₂ n₁ n₂ x =
      (stdGaussian (EuclideanSpace ℝ (Fin n₁))).map
        (fun z : EuclideanSpace ℝ (Fin n₁) ↦
          WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + z i) := by
    rw [← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hprod_map : (Measure.pi fun i : Fin n₁ ↦
        (awgnSingleKernel (coopGainProfile h₁ h₂ n₂ i)).comap
          (fun x' : EuclideanSpace ℝ (Fin n₁) ↦ x' i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x) =
        (Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1).map
          (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
            Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + w i) := by
      refine Measure.pi_eq fun t ht ↦ ?_
      have hmeas_shift : Measurable (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
          Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + w i) := by fun_prop
      rw [Measure.map_apply hmeas_shift (MeasurableSet.univ_pi ht)]
      have hpre_pi : (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
          Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + w i) ⁻¹' Set.pi Set.univ t =
          Set.pi Set.univ (fun i : Fin n₁ ↦
            (fun z ↦ Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + z) ⁻¹' t i) := by
        ext w; simp [Set.mem_pi]
      rw [hpre_pi, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Kernel.comap_apply, awgnSingleKernel_apply,
        ← Measure.map_apply (measurable_const_add _) (ht i),
        gaussianReal_map_const_add, zero_add]
    rw [coopEffectiveKernel, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
      kernelPi_apply, hprod_map, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
    rfl
  have hmeas_sum_u : Measurable (fun z : EuclideanSpace ℝ (Fin n₁) ↦
      ∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (u i)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * u i + z i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_awgnSingleInfoDensity _ P (u i)).comp
        ((measurable_const_add _).comp
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
  have hmeas_block : Measurable (fun y : EuclideanSpace ℝ (Fin n₁) ↦
      infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
        (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n₁) ↦
        infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
          (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y) =
        fun y ↦ ∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (x i) (y i) :=
      funext (coopEffective_infoDensity_eq_sum hh₁.le hh₂.le hP.le n₁ n₂ x)
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_awgnSingleInfoDensity _ P (x i)).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
  have hprob_eq : (coopEffectiveKernel h₁ h₂ n₁ n₂ x).real
      {y | infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
        (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y ≤ Real.logb 2 γ} =
      (stdGaussian (EuclideanSpace ℝ (Fin n₁))).real
        {z | (∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (u i)
          (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * u i + z i)) ≤ Real.logb 2 γ} := by
    rw [hlaw_x, measureReal_def,
      Measure.map_apply (by fun_prop) (measurableSet_le hmeas_block measurable_const)]
    have hpre : (fun z : EuclideanSpace ℝ (Fin n₁) ↦
        WithLp.toLp 2 fun i : Fin n₁ ↦
          Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * x i + z i) ⁻¹'
        {y | infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
          (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y ≤ Real.logb 2 γ} =
        O ⁻¹' {z | (∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (u i)
          (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * u i + z i)) ≤ Real.logb 2 γ} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        coopEffective_infoDensity_eq_sum hh₁.le hh₂.le hP.le,
        hsum_inv h₁ h₂ P hh₁.le hh₂.le hP.le z]
    rw [hpre, ← Measure.map_apply O.continuous.measurable
      (measurableSet_le hmeas_sum_u measurable_const), stdGaussian_map O, measureReal_def]
  let μ_Pi : Measure (Fin n₁ → ℝ) := Measure.pi (fun _ : Fin n₁ ↦ gaussianReal 0 1)
  let Z : ℕ → (Fin n₁ → ℝ) → ℝ := fun j w ↦
    if hj : j < n₁ then
      awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) P (u ⟨j, hj⟩)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + w ⟨j, hj⟩)
    else 0
  have hmeas_Z : ∀ j, Measurable (Z j) := fun j ↦ by
    dsimp only [Z]
    split_ifs with hj
    · exact (measurable_awgnSingleInfoDensity _ P _).comp
        ((measurable_const_add _).comp (measurable_pi_apply (⟨j, hj⟩ : Fin n₁)))
    · exact measurable_const
  have hpi_eq : (stdGaussian (EuclideanSpace ℝ (Fin n₁))).real
      {z | (∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (u i)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * u i + z i)) ≤ Real.logb 2 γ} =
      μ_Pi.real {w : Fin n₁ → ℝ | (∑ j ∈ Finset.range n₁, Z j w) ≤ Real.logb 2 γ} := by
    rw [← map_pi_eq_stdGaussian, measureReal_def,
      Measure.map_apply (WithLp.measurable_toLp 2 _)
        (measurableSet_le hmeas_sum_u measurable_const), measureReal_def]
    congr 2
    refine Set.ext fun w ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum_eq : (∑ i : Fin n₁, awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ i) P (u i)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ i) * u i + w i)) =
        ∑ j ∈ Finset.range n₁, Z j w := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Z j w) n₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Z, i.isLt]
    rw [hsum_eq]
  have hindZ : iIndepFun ((Finset.range n₁).restrict Z) μ_Pi := by
    have hcoord : iIndepFun (fun i : Fin n₁ ↦ fun w : Fin n₁ → ℝ ↦ w i) μ_Pi :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let emb : Finset.range n₁ ↪ Fin n₁ :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩
    have hsub := hcoord.precomp emb.injective
    have heq : (Finset.range n₁).restrict Z =
        fun j : Finset.range n₁ ↦
          (fun z : ℝ ↦ awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ (emb j)) P (u (emb j))
            (Real.sqrt (coopGainProfile h₁ h₂ n₂ (emb j)) * u (emb j) + z)) ∘
            (fun w : Fin n₁ → ℝ ↦ w (emb j)) := by
      ext j w
      have hj : j.1 < n₁ := Finset.mem_range.mp j.2
      have hemb : emb j = ⟨j.1, hj⟩ := rfl
      change Z j.1 w = awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ (emb j)) P (u (emb j))
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ (emb j)) * u (emb j) + w (emb j))
      rw [hemb]; simp [Z, hj]
    rw [heq]
    exact hsub.comp _ fun j ↦ (measurable_awgnSingleInfoDensity _ P _).comp (measurable_const_add _)
  have hg_bounds : ∀ i : Fin n₁,
      h₁ ≤ coopGainProfile h₁ h₂ n₂ i ∧ coopGainProfile h₁ h₂ n₂ i ≤ h₂ := fun i ↦ by
    dsimp only [coopGainProfile]
    split_ifs <;> [exact ⟨h12.le, le_rfl⟩; exact ⟨le_rfl, h12.le⟩]
  have hmean_j : ∀ j (hj : j < n₁), ∫ w, Z j w ∂μ_Pi =
      gaussianCap (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P) +
        (Real.logb 2 (Real.exp 1) / (2 * (1 + coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P))) *
          coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * (u ⟨j, hj⟩ ^ 2 - P) := by
    intro j hj
    have hg_nn : 0 ≤ coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ := hh₁.le.trans (hg_bounds ⟨j, hj⟩).1
    have hmp := measurePreserving_eval (fun _ : Fin n₁ ↦ gaussianReal 0 1) ⟨j, hj⟩
    let f₁ : ℝ → ℝ := fun z ↦
      awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) P (u ⟨j, hj⟩)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z)
    have hcomp_eq : Z j = f₁ ∘ Function.eval ⟨j, hj⟩ := by ext w; simp [Z, hj, f₁]
    have hmap_int : ∫ z, f₁ z ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact ((measurable_awgnSingleInfoDensity _ P _).comp
          (measurable_const_add _)).aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq]
    exact awgnSingleInfoDensity_mean hg_nn hP.le _
  have hvar_j : ∀ j (hj : j < n₁), ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi =
      ((Real.logb 2 (Real.exp 1)) ^ 2 /
        (4 * (1 + coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P) ^ 2)) *
        (4 * coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * u ⟨j, hj⟩ ^ 2 +
          2 * (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) ^ 2 * P ^ 2) := by
    intro j hj
    have hg_nn : 0 ≤ coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ := hh₁.le.trans (hg_bounds ⟨j, hj⟩).1
    have hmp := measurePreserving_eval (fun _ : Fin n₁ ↦ gaussianReal 0 1) ⟨j, hj⟩
    rw [hmean_j j hj]
    let f₂ : ℝ → ℝ := fun z ↦
      (awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) P (u ⟨j, hj⟩)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z) -
        (∫ z', awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) P (u ⟨j, hj⟩)
          (Real.sqrt (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z')
          ∂gaussianReal 0 1)) ^ 2
    have hcomp_eq : (fun w : Fin n₁ → ℝ ↦
        (Z j w - (gaussianCap (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P) +
          (Real.logb 2 (Real.exp 1) / (2 * (1 + coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P))) *
            coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * (u ⟨j, hj⟩ ^ 2 - P))) ^ 2) =
        f₂ ∘ Function.eval ⟨j, hj⟩ := by
      ext w
      simp only [f₂, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
        awgnSingleInfoDensity_mean hg_nn hP.le]
    have hmap_int : ∫ x, f₂ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₂ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by
          rw [hmp.map_eq]
          exact (((measurable_awgnSingleInfoDensity _ P _).comp
            (measurable_const_add _)).sub_const _).pow_const 2 |>.aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq]
    exact awgnSingleInfoDensity_variance hg_nn hP.le _
  have h3_j : ∀ j < n₁, Integrable (fun w ↦ |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3) μ_Pi ∧
      (∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤ C₃ := by
    intro j hj
    have hg_nn : 0 ≤ coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ := hh₁.le.trans (hg_bounds ⟨j, hj⟩).1
    have hg_ge : h₁ ≤ coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ := (hg_bounds ⟨j, hj⟩).1
    have hg_le : coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ ≤ h₂ := (hg_bounds ⟨j, hj⟩).2
    have hmp := measurePreserving_eval (fun _ : Fin n₁ ↦ gaussianReal 0 1) ⟨j, hj⟩
    rw [hmean_j j hj]
    let g₁ : ℝ → ℝ := fun z ↦
      |awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) P (u ⟨j, hj⟩)
        (Real.sqrt (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z) -
        (∫ z', awgnSingleInfoDensity (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) P (u ⟨j, hj⟩)
          (Real.sqrt (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z')
          ∂gaussianReal 0 1)| ^ 3
    have hg₁_int : Integrable g₁ (gaussianReal 0 1) :=
      integrable_awgnSingleInfoDensity_centered_cube hg_nn hP.le hBx_pos.le (hu_le ⟨j, hj⟩)
    have hcomp_eq : (fun w : Fin n₁ → ℝ ↦
        |Z j w - (gaussianCap (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P) +
          (Real.logb 2 (Real.exp 1) / (2 * (1 + coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P))) *
            coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * (u ⟨j, hj⟩ ^ 2 - P))| ^ 3) =
        g₁ ∘ Function.eval ⟨j, hj⟩ := by
      ext w
      simp only [g₁, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
        awgnSingleInfoDensity_mean hg_nn hP.le]
    have hmap_int : ∫ x, g₁ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (g₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hg₁_int.aestronglyMeasurable)
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]; exact hmp.integrable_comp_of_integrable hg₁_int
    · rw [hcomp_eq, ← hmap_int, hmp.map_eq]
      refine (awgnSingleInfoDensity_third_moment_le hg_nn hP.le hBx_pos.le (hu_le ⟨j, hj⟩)).trans ?_
      dsimp only [C₃]
      have hden_le : Real.logb 2 (Real.exp 1) / (2 * (1 + coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P)) ≤
          Real.logb 2 (Real.exp 1) / (2 * (1 + h₁ * P)) := by
        refine div_le_div_of_nonneg_left hlog.le (by positivity) ?_
        have hg_mul : h₁ * P ≤ coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * P :=
          mul_le_mul_of_nonneg_right hg_ge hP.le
        linarith
      have hnum_le : 32 * (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * B_x) ^ ((3 : ℝ) / 2) +
          16 * (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) ^ 3 * P ^ 3 ≤
          32 * (h₂ * B_x) ^ ((3 : ℝ) / 2) + 16 * h₂ ^ 3 * P ^ 3 := by
        have hr1 : (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩ * B_x) ^ ((3 : ℝ) / 2) ≤
            (h₂ * B_x) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (mul_nonneg hg_nn hBx_pos.le)
            (mul_le_mul_of_nonneg_right hg_le hBx_pos.le) (by norm_num)
        have hr2 : (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) ^ 3 ≤ h₂ ^ 3 :=
          pow_le_pow_left₀ hg_nn hg_le 3
        have hp3 : 0 ≤ P ^ 3 := pow_nonneg hP.le 3
        have hr2' : 16 * (coopGainProfile h₁ h₂ n₂ ⟨j, hj⟩) ^ 3 * P ^ 3 ≤
            16 * h₂ ^ 3 * P ^ 3 := by gcongr
        linarith
      gcongr
  have hsplit_fin : ∀ f : Fin n₁ → ℝ,
      ∑ i : Fin n₁, f i =
        (∑ j : Fin n₂, f (Fin.castLE hn j)) + ∑ k : Fin (n₁ - n₂), f ⟨n₂ + k.1, by omega⟩ := by
    intro f
    let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    rw [← Fintype.sum_equiv fEquiv (fun s ↦ f (fEquiv s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
  have hu_pref_sum : ∑ j : Fin n₂, u (Fin.castLE hn j) ^ 2 = ‖prefixVec hn x‖ ^ 2 := by
    rw [← hsum_u_pref, hsplit_fin]
    have h0 : ∑ k : Fin (n₁ - n₂),
        (if ((⟨n₂ + k.1, by omega⟩ : Fin n₁) : ℕ) < n₂ then u ⟨n₂ + k.1, by omega⟩ ^ 2 else 0) =
        0 := Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ (n₂ + k.1 < n₂) := by omega
      simp [hk]
    have h1 : ∑ j : Fin n₂,
        (if ((Fin.castLE hn j : Fin n₁) : ℕ) < n₂ then u (Fin.castLE hn j) ^ 2 else 0) =
        ∑ j : Fin n₂, u (Fin.castLE hn j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    dsimp only at h0 h1 ⊢; linarith
  have hu_suff_sum : ∑ k : Fin (n₁ - n₂), u ⟨n₂ + k.1, by omega⟩ ^ 2 = ‖suffixVec hn x‖ ^ 2 := by
    rw [← hsum_u_suff, hsplit_fin]
    have h0 : ∑ j : Fin n₂,
        (if ((Fin.castLE hn j : Fin n₁) : ℕ) < n₂ then 0 else u (Fin.castLE hn j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [j.isLt]
    have h1 : ∑ k : Fin (n₁ - n₂),
        (if ((⟨n₂ + k.1, by omega⟩ : Fin n₁) : ℕ) < n₂ then 0 else u ⟨n₂ + k.1, by omega⟩ ^ 2) =
        ∑ k : Fin (n₁ - n₂), u ⟨n₂ + k.1, by omega⟩ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : ¬ (n₂ + k.1 < n₂) := by omega
        simp [hk]
    dsimp only at h0 h1 ⊢; linarith
  have hS₁_eq : ‖prefixVec hn x‖ ^ 2 =
      (n₁ : ℝ) * P - ((n₁ : ℝ) * P - ‖x‖ ^ 2) - ‖suffixVec hn x‖ ^ 2 := by
    have := norm_sq_eq_prefixVec_add_suffixVec hn x
    linarith
  have hopt_h := (hRho_rhoOpt hh₁.le hh₂ h12).2.2
  have hμ_eq : (∑ j ∈ Finset.range n₁, ∫ w, Z j w ∂μ_Pi) =
      (n₁ : ℝ) * satoCOpt h₁ h₂ p P + cRho2 h₁ h₂ P (rhoOpt h₁ h₂) * ‖suffixVec hn x‖ ^ 2 -
        (Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P))) * h₂ * ((n₁ : ℝ) * P - ‖x‖ ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n₁ ↦ hmean_j i.1 i.2]
    rw [hsplit_fin]
    have hg1 : ∀ j : Fin n₂, coopGainProfile h₁ h₂ n₂ (Fin.castLE hn j) = h₂ := fun j ↦ by
      dsimp only [coopGainProfile]; simp [j.isLt]
    have hg2 : ∀ k : Fin (n₁ - n₂),
        coopGainProfile h₁ h₂ n₂ (⟨n₂ + k.1, by omega⟩ : Fin n₁) = h₁ := fun k ↦ by
      have hk : ¬ (n₂ + k.1 < n₂) := by omega
      dsimp only [coopGainProfile]; simp [hk]
    simp_rw [hg1, hg2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      hu_pref_sum, hu_suff_sum, hS₁_eq, hnp, hdiff_r]
    rw [satoCOpt_def, cRho2_def, hopt_h]
    have hd1 : 1 + h₁ * P ≠ 0 := by positivity
    have hd2 : 1 + h₂ * P ≠ 0 := by positivity
    field_simp
    ring
  have hV_eq : (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi) =
      (n₁ : ℝ) * vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) +
        vRho2 h₁ h₂ P (rhoOpt h₁ h₂) * ‖suffixVec hn x‖ ^ 2 -
        (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (4 * h₂)) *
          ((n₁ : ℝ) * P - ‖x‖ ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n₁ ↦ hvar_j i.1 i.2]
    rw [hsplit_fin]
    have hg1 : ∀ j : Fin n₂, coopGainProfile h₁ h₂ n₂ (Fin.castLE hn j) = h₂ := fun j ↦ by
      dsimp only [coopGainProfile]; simp [j.isLt]
    have hg2 : ∀ k : Fin (n₁ - n₂),
        coopGainProfile h₁ h₂ n₂ (⟨n₂ + k.1, by omega⟩ : Fin n₁) = h₁ := fun k ↦ by
      have hk : ¬ (n₂ + k.1 < n₂) := by omega
      dsimp only [coopGainProfile]; simp [hk]
    simp_rw [hg1, hg2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hu_pref_sum, hu_suff_sum, hS₁_eq, hnp, hdiff_r]
    rw [vRho1_def, vRho2_def, hopt_h]
    have hd1 : (1 + h₁ * P) ^ 2 ≠ 0 := by positivity
    have hd2 : (1 + h₂ * P) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hV_ge_V₀ : (n₁ : ℝ) * V₀ ≤
      ∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc (n₁ : ℝ) * V₀ = ∑ _i : Fin n₁, V₀ := by simp
      _ ≤ ∑ i : Fin n₁, ∫ w, (Z i.1 w - ∫ w', Z i.1 w' ∂μ_Pi) ^ 2 ∂μ_Pi := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hvar_j i.1 i.2]
        dsimp only [V₀]
        have hg_ge := (hg_bounds i).1
        have hg_le := (hg_bounds i).2
        have hg_nn : 0 ≤ coopGainProfile h₁ h₂ n₂ i := hh₁.le.trans hg_ge
        have hpos_g : 0 < 1 + coopGainProfile h₁ h₂ n₂ i * P := by
          have := mul_nonneg hg_nn hP.le; linarith
        have hden : (Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2) ≤
            (Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + coopGainProfile h₁ h₂ n₂ i * P) ^ 2) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          gcongr
        have hnum : 2 * h₁ ^ 2 * P ^ 2 ≤
            4 * coopGainProfile h₁ h₂ n₂ i * u i ^ 2 +
              2 * (coopGainProfile h₁ h₂ n₂ i) ^ 2 * P ^ 2 := by
          have hsq_g : h₁ ^ 2 ≤ (coopGainProfile h₁ h₂ n₂ i) ^ 2 :=
            pow_le_pow_left₀ hh₁.le hg_ge 2
          have hnn_u : 0 ≤ 4 * coopGainProfile h₁ h₂ n₂ i * u i ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) hg_nn) (sq_nonneg _)
          have hsq_p : 0 ≤ P ^ 2 := sq_nonneg P
          have hterm2 : 2 * h₁ ^ 2 * P ^ 2 ≤ 2 * (coopGainProfile h₁ h₂ n₂ i) ^ 2 * P ^ 2 := by
            gcongr
          linarith
        exact mul_le_mul hden hnum (by positivity) (by positivity)
  have hV_pos : 0 < (n₁ : ℝ) * vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) +
      vRho2 h₁ h₂ P (rhoOpt h₁ h₂) * ‖suffixVec hn x‖ ^ 2 -
      (((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (4 * h₂)) *
        ((n₁ : ℝ) * P - ‖x‖ ^ 2) := by
    rw [← hV_eq]
    exact lt_of_lt_of_le (mul_pos hn₁_pos hV₀_pos) hV_ge_V₀
  refine ⟨hV_pos, ?_⟩
  rw [hprob_eq, hpi_eq]
  have hV_pos' : 0 < ∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi :=
    lt_of_lt_of_le (mul_pos hn₁_pos hV₀_pos) hV_ge_V₀
  have hBE := berryEsseen_sum_le_bounds Z (fun j _ ↦ hmeas_Z j)
    hindZ (fun j hj ↦ (h3_j j hj).1) hV_pos' (Real.logb 2 γ)
  have hBE_rhs : 27 * (∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
      (Real.sqrt (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 ≤
      coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁ := by
    have hsum3 : (∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤
        (n₁ : ℝ) * C₃ := by
      calc ∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi
          ≤ ∑ _j ∈ Finset.range n₁, C₃ := Finset.sum_le_sum fun j hj ↦
            (h3_j j (Finset.mem_range.mp hj)).2
        _ = (n₁ : ℝ) * C₃ := by simp
    have hden : (Real.sqrt ((n₁ : ℝ) * V₀)) ^ 3 ≤
        (Real.sqrt (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hV_ge_V₀) 3
    have hden_eq : (Real.sqrt ((n₁ : ℝ) * V₀)) ^ 3 =
        ((n₁ : ℝ) * Real.sqrt n₁) * (Real.sqrt V₀) ^ 3 := by
      rw [Real.sqrt_mul hn₁_pos.le, mul_pow,
        show (Real.sqrt n₁) ^ 3 = (n₁ : ℝ) * Real.sqrt n₁ by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hn₁_pos.le]]
    calc 27 * (∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
          (Real.sqrt (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3
        ≤ 27 * ((n₁ : ℝ) * C₃) / (Real.sqrt ((n₁ : ℝ) * V₀)) ^ 3 := by gcongr
      _ = coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁ := by
          rw [hden_eq]; dsimp only [coopSatoOutageConst, C₃, V₀, B_x]
          field_simp [hn₁_pos.ne', (Real.sqrt_pos.mpr hn₁_pos).ne',
            (Real.sqrt_pos.mpr hV₀_pos).ne']
  rw [hμ_eq, hV_eq] at hBE
  rw [hV_eq] at hBE_rhs
  have hlow := (abs_sub_le_iff.mp hBE).2
  linarith

end Papers.arxiv_2202_02110

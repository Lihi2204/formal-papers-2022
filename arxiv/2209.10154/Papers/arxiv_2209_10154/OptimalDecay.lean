module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v2), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_10154.SupercriticalProfile

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal `L²` Estimates Across All Damping Regimes and Dimension Classification

This module completes the asymptotic `L²`-norm analysis of mild solutions to the wave equation with
critical logarithmic damping `u_tt - Δu + μ log(I + (-Δ)^{1/2}) u_t = 0` on `ℝⁿ` (`n ≥ 1`):

1. **Supercritical regime (`μ > 2`, Section 4)**: two-sided `t^{2 - n}` estimates for
   `I₀(t) = ∫_{|ξ| ≤ δ₁} ‖ν(t, ξ)‖² dξ` and **Theorem 1.4** (`theorem_1_4_supercritical_optimal`).
2. **Subcritical regime (`0 < μ < 2`, Section 5)**: high-frequency exponential decay of `χ`,
   **Lemma 5.1** (`lemma51_chiProfile_lowFreq`) giving two-sided `t^{2 - n}` bounds for
   `∫_{|ξ| ≤ 1} ‖χ(t, ξ)‖² dξ`, and **Theorem 1.2** (`theorem_1_2_subcritical_optimal`).
3. **Critical regime (`μ = 2`, Section 6)**: high-frequency exponential decay of `ν_crit`,
   two-sided `t^{2 - n}` low-frequency estimates (`nuCritProfile_ball_bounds`), and **Theorem 1.6**
   (`theorem_1_6_critical_optimal`).
4. **Unified optimal rates & low-dimensional classification (Remarks 1.2 & 1.4)**:
   `optimal_decay_all_mu`, `norm_waveSol_dim1_blowup` (`√t` infinite-time blowup for `n = 1`),
   and `norm_waveSol_dim2_bounded_away` (no decay and no blowup for `n = 2`), for all `μ > 0`.
5. **Intended-domain non-vacuity**: explicit Gaussian Schwartz initial data
   `(gaussianInitH1 n, gaussianInitL2 n) ∈ (H¹ ∩ L¹) × (L² ∩ L^{1,1})` with `P₁ ≠ 0`.

## Main declarations

- `Papers.arxiv_2209_10154.nuDiffProfile_ball_bounds`,
  `Papers.arxiv_2209_10154.theorem_1_4_supercritical_optimal`.
- `Papers.arxiv_2209_10154.chiProfile_highFreq_decay`,
  `Papers.arxiv_2209_10154.lemma51_chiProfile_lowFreq`,
  `Papers.arxiv_2209_10154.theorem_1_2_subcritical_optimal`.
- `Papers.arxiv_2209_10154.nuCritProfile_highFreq_decay`,
  `Papers.arxiv_2209_10154.nuCritProfile_ball_bounds`,
  `Papers.arxiv_2209_10154.theorem_1_6_critical_optimal`.
- `Papers.arxiv_2209_10154.optimal_decay_all_mu`,
  `Papers.arxiv_2209_10154.norm_waveSol_dim1_blowup`,
  `Papers.arxiv_2209_10154.norm_waveSol_dim2_bounded_away`.
- `Papers.arxiv_2209_10154.gaussianInitH1`, `Papers.arxiv_2209_10154.gaussianInitL2`,
  `Papers.arxiv_2209_10154.gaussianInit_joint_nonvacuity`.

## Source correspondence

From `arXiv:2209.10154v2` (`main.tex`):
- Section 1 & Section 4 (`\label{CR-4}`, Theorem 1.4):
  `nuDiffProfile_ball_bounds`, `theorem_1_4_supercritical_optimal`.
- Section 1 & Section 5 (`\label{high-freq-nu}`, Lemma 5.1,
  Theorem 1.2): `chiProfile_highFreq_decay`, `lemma51_chiProfile_lowFreq`,
  `theorem_1_2_subcritical_optimal`.
- Section 1 & Section 6 (`\label{ike-202}`,
  Theorem 1.6): `nuCritProfile_highFreq_decay`, `nuCritProfile_ball_bounds`,
  `theorem_1_6_critical_optimal`.
- Section 1 Remarks (`n = 1` blowup, `n = 2` non-decay/non-blowup):
  `optimal_decay_all_mu`, `norm_waveSol_dim1_blowup`, `norm_waveSol_dim2_bounded_away`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal Real BesselPotentialSpace SchwartzMap

/-! ### Shared Algebraic, Radial-Volume, and Lower-Bound Helpers -/

private lemma norm_sq_ge_half_sub (a b : ℂ) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b - a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖b‖ + ‖b - a‖ := by
    calc
      ‖a‖ = ‖b + (a - b)‖ := by ring_nf
      _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _
      _ = ‖b‖ + ‖b - a‖ := by rw [norm_sub_rev]
  have hsq : ‖a‖ ^ 2 ≤ (‖b‖ + ‖b - a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖b‖ - ‖b - a‖)]

private lemma norm_sq_le_two_add (a b : ℂ) :
    ‖b‖ ^ 2 ≤ 2 * ‖b - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
  have htri : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by
    calc
      ‖b‖ = ‖(b - a) + a‖ := by ring_nf
      _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
  have hsq : ‖b‖ ^ 2 ≤ (‖b - a‖ + ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖b - a‖ - ‖a‖)]

private lemma sqrt_sum_four_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤ a + b + c + d := by
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
    have hnn : 0 ≤ a * b + a * c + a * d + b * c + b * d + c * d := by positivity
    linarith [show (a + b + c + d) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
      2 * (a * b + a * c + a * d + b * c + b * d + c * d) by ring]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma rpow_two_sub_nat_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ (2 : ℝ) * t ^ (-(n : ℝ)) = t ^ (2 - (n : ℝ)) := by
  rw [← Real.rpow_add ht, sub_eq_add_neg]

private lemma ae_ne_zero_euclidean (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ξ ≠ 0 := by
  rw [ae_iff]
  have hsub : {ξ : EuclideanSpace ℝ (Fin n) | ¬ ξ ≠ 0} ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 0 := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq, not_not] at hξ
    simp [hξ]
  exact measure_mono_null hsub (sphere_volume_zero hn 0)

private lemma setIntegral_const_closedBall_radial {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (K : ℝ) :
    ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, K =
      surfaceArea n * (R ^ n / n) * K := by
  rw [integral_radial_closedBall_eq hn (fun _ ↦ K) hR]
  have heq : ∫ r in Set.Ioc 0 R, r ^ (n - 1) * K =
      K * ∫ r in Set.Ioc 0 R, r ^ (n - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ mul_comm _ _
  have hpow : ∫ r in Set.Ioc 0 R, r ^ (n - 1) = R ^ n / n := by
    rw [← intervalIntegral.integral_of_le hR]
    have hderiv : ∀ x ∈ Set.uIcc 0 R, HasDerivAt (fun r : ℝ ↦ r ^ n / n) (x ^ (n - 1)) x := by
      intro x _
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert (hasDerivAt_pow n x).div_const (n : ℝ) using 1
      field_simp
    have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (n - 1)) volume 0 R :=
      (continuous_pow (n - 1)).intervalIntegrable 0 R
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [Nat.ne_of_gt hn] using hsub
  rw [heq, hpow]
  ring

private lemma closedBall_rpow_lower_of_ae {n : ℕ} (hn : 1 ≤ n) {a t R_big c₀ : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hR_le : 1 / (a * t) ≤ R_big)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (P₁ : ℂ)
    (hint : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖f ξ‖ ^ 2)
      (Metric.closedBall 0 R_big))
    (hpt : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (1 / (a * t))) : Measure (EuclideanSpace ℝ (Fin n))),
      t ^ 2 * c₀ * ‖P₁‖ ^ 2 ≤ ‖f ξ‖ ^ 2) :
    surfaceArea n / n * (c₀ / a ^ n) * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_big, ‖f ξ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let R : ℝ := 1 / (a * t)
  have hR_pos : 0 < R := by positivity
  have hsub : Metric.closedBall (0 : E) R ⊆ Metric.closedBall (0 : E) R_big :=
    Metric.closedBall_subset_closedBall hR_le
  have hint_R : IntegrableOn (fun ξ : E ↦ ‖f ξ‖ ^ 2) (Metric.closedBall 0 R) :=
    hint.mono_set hsub
  let K : ℝ := t ^ 2 * c₀ * ‖P₁‖ ^ 2
  have hconst_int : IntegrableOn (fun _ : E ↦ K) (Metric.closedBall 0 R) :=
    integrableOn_const (hs := (isCompact_closedBall (0 : E) R).measure_lt_top.ne)
  have hmono1 : ∫ _ in Metric.closedBall (0 : E) R, K ≤
      ∫ ξ in Metric.closedBall (0 : E) R, ‖f ξ‖ ^ 2 :=
    integral_mono_ae hconst_int hint_R hpt
  have hmono2 : ∫ ξ in Metric.closedBall (0 : E) R, ‖f ξ‖ ^ 2 ≤
      ∫ ξ in Metric.closedBall (0 : E) R_big, ‖f ξ‖ ^ 2 :=
    setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
  have hconst_eval : ∫ _ in Metric.closedBall (0 : E) R, K =
      surfaceArea n / n * (c₀ / a ^ n) * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
    rw [setIntegral_const_closedBall_radial hn hR_pos.le K]
    have hR_pow : R ^ n = 1 / a ^ n * t ^ (-(n : ℝ)) := by
      dsimp only [R]
      rw [one_div, inv_pow, mul_pow, mul_inv, ← Real.rpow_natCast t n, ← Real.rpow_neg ht.le,
        ← one_div]
    rw [hR_pow]
    dsimp only [K]
    calc
      surfaceArea n * ((1 / a ^ n * t ^ (-(n : ℝ))) / n) * (t ^ 2 * c₀ * ‖P₁‖ ^ 2) =
          (surfaceArea n / n * (c₀ / a ^ n)) * ‖P₁‖ ^ 2 * (t ^ (2 : ℝ) * t ^ (-(n : ℝ))) := by
        rw [Real.rpow_two]; ring
      _ = surfaceArea n / n * (c₀ / a ^ n) * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
        rw [rpow_two_sub_nat_eq ht n]
  exact hconst_eval ▸ hmono1.trans hmono2

private lemma profile_highFreq_decay_of_bound {n : ℕ} (hn : 1 ≤ n) {μ η K : ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hK : 0 < K)
    (prof : ℝ → ℂ → EuclideanSpace ℝ (Fin n) → ℂ)
    (hmeas : ∀ t (P₁ : ℂ), AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖prof t P₁ ξ‖ ^ 2) volume)
    (hbound : ∀ t (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)), η ≤ ‖ξ‖ →
      ‖prof t P₁ ξ‖ ^ 2 ≤ K * ‖P₁‖ ^ 2 * (1 + ‖ξ‖) ^ (-μ * t)) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖prof t P₁ ξ‖ ^ 2)
        {ξ | η ≤ ‖ξ‖} ∧
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | η ≤ ‖ξ‖}, ‖prof t P₁ ξ‖ ^ 2 ≤
        C * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, _, C_high, hC_high, α, hα, t_ext, ht_ext, _, hhigh⟩ :=
    radial_one_add_rpow_ball_and_ext hn hμ hη (by norm_num : (-1 : ℝ) < 0)
  refine ⟨K * C_high, mul_pos hK hC_high, α, hα, t_ext, ht_ext, fun t ht P₁ ↦ ?_⟩
  obtain ⟨hint_rad, hle_rad⟩ := hhigh t ht
  have hpt : ∀ᵐ ξ ∂(volume.restrict {ξ : E | η ≤ ‖ξ‖} : Measure E),
      ‖prof t P₁ ξ‖ ^ 2 ≤ K * ‖P₁‖ ^ 2 * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_le measurable_const continuous_norm.measurable)] with ξ (hξ : η ≤ ‖ξ‖)
    simpa only [Real.rpow_zero, mul_one] using hbound t P₁ ξ hξ
  obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_le_mul (hmeas t P₁) (fun _ ↦ sq_nonneg _)
    (by positivity : 0 ≤ K * ‖P₁‖ ^ 2) hpt hint_rad hle_rad
  exact ⟨hint, hle.trans_eq (by ring)⟩

private lemma three_region_integral_eq {n : ℕ} (hn : 1 ≤ n) {δ₁ δ : ℝ} (hδ₁ : δ₁ ≤ δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume) :
    ∫ ξ, f ξ =
      (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁, f ξ) +
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ}, f ξ) +
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | δ ≤ ‖ξ‖}, f ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  let B₁ : Set E := Metric.closedBall 0 δ₁
  let A_m : Set E := {ξ | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ}
  have hcov : Metric.closedBall (0 : E) δ = B₁ ∪ A_m := by
    ext ξ
    simp only [B₁, A_m, mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
    exact ⟨fun hle ↦ (le_or_gt ‖ξ‖ δ₁).elim Or.inl fun h1 ↦ Or.inr ⟨h1.le, hle⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans hδ₁) And.right⟩
  have hdisj : AEDisjoint volume B₁ A_m := by
    rw [AEDisjoint]
    have hsub : B₁ ∩ A_m ⊆ Metric.sphere (0 : E) δ₁ := fun ξ hξ ↦ by
      simp only [B₁, A_m, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq,
        mem_sphere_zero_iff_norm] at hξ ⊢
      exact le_antisymm hξ.1 hξ.2.1
    exact measure_mono_null hsub (sphere_volume_zero hn δ₁)
  have hAm_meas : MeasurableSet A_m :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  rw [integral_univ_eq_closedBall_add_exterior hn δ hf, hcov,
    setIntegral_union₀ hdisj hAm_meas.nullMeasurableSet hf.integrableOn hf.integrableOn]

private lemma setIntegral_norm_sq_ge_half_sub {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) S)
    (hg : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) S)
    (hdiff : IntegrableOn (fun ξ ↦ ‖f ξ - g ξ‖ ^ 2) S) :
    (1 / 2 : ℝ) * (∫ ξ in S, ‖g ξ‖ ^ 2) - (∫ ξ in S, ‖f ξ - g ξ‖ ^ 2) ≤
      ∫ ξ in S, ‖f ξ‖ ^ 2 := by
  have hdom : IntegrableOn (fun ξ ↦ (1 / 2 : ℝ) * ‖g ξ‖ ^ 2 - ‖f ξ - g ξ‖ ^ 2) S :=
    (hg.const_mul _).sub hdiff
  have hmono := integral_mono hdom hf fun ξ ↦ norm_sq_ge_half_sub (g ξ) (f ξ)
  rwa [integral_sub (hg.const_mul _) hdiff, integral_const_mul] at hmono

private lemma choose_t0_for_lower_bound (n : ℕ) {C_low C_err D : ℝ}
    (hC_low : 0 < C_low) (hC_err : 0 ≤ C_err) (hD : 0 ≤ D) (t_base : ℝ) (P₁ : ℂ) :
    ∃ t₀ ≥ t_base, 1 ≤ t₀ ∧ ∀ t ≥ t₀, P₁ ≠ 0 →
      C_err * D * t ^ (-(n : ℝ)) ≤ (1 / 4 : ℝ) * C_low * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
  by_cases hP : P₁ = 0
  · refine ⟨max t_base 1, le_max_left _ _, le_max_right _ _, fun _ _ hne ↦ absurd hP hne⟩
  · have hPpos : 0 < ‖P₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hP)
    let B : ℝ := 4 * C_err * D / (C_low * ‖P₁‖ ^ 2)
    have hB : 0 ≤ B := by positivity
    let t₀ := max t_base (max 1 (Real.sqrt B))
    refine ⟨t₀, le_max_left _ _, (le_max_left 1 _).trans (le_max_right _ _), fun t ht _ ↦ ?_⟩
    have ht1 : 1 ≤ t := ((le_max_left 1 _).trans (le_max_right _ _)).trans ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hsqrt_le : Real.sqrt B ≤ t := ((le_max_right 1 _).trans (le_max_right _ _)).trans ht
    have hB_le : B ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt hB] at this
    have hmul : 4 * C_err * D ≤ C_low * ‖P₁‖ ^ 2 * t ^ 2 := by
      dsimp only [B] at hB_le
      exact ((div_le_iff₀ (by positivity)).mp hB_le).trans_eq (mul_comm _ _)
    have hpow_nn : 0 ≤ t ^ (-(n : ℝ)) := Real.rpow_nonneg htpos.le _
    calc
      C_err * D * t ^ (-(n : ℝ)) = (1 / 4 : ℝ) * (4 * C_err * D) * t ^ (-(n : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * (C_low * ‖P₁‖ ^ 2 * t ^ 2) * t ^ (-(n : ℝ)) := by gcongr
      _ = (1 / 4 : ℝ) * C_low * ‖P₁‖ ^ 2 * (t ^ (2 : ℝ) * t ^ (-(n : ℝ))) := by
        rw [Real.rpow_two]; ring
      _ = (1 / 4 : ℝ) * C_low * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
        rw [rpow_two_sub_nat_eq htpos n]

private lemma norm_sq_h1ToLp_waveSol_eq (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ^ 2 =
      (2 * π) ^ (-(n : ℝ)) * ∫ ξ : EuclideanSpace ℝ (Fin n),
        ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  rw [integral_norm_sq_angularFourier, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← mul_assoc, ← Real.rpow_natCast _ n, ← Real.rpow_add Real.two_pi_pos,
    neg_add_cancel, Real.rpow_zero, one_mul]

private lemma norm_wave_sub_profile_l2_lower {n : ℕ} {μ t C_low C_err D R : ℝ}
    (htpos : 0 < t) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {prof : EuclideanSpace ℝ (Fin n) → ℂ} (hC_low : 0 < C_low)
    (hprof_int : IntegrableOn (fun ξ ↦ ‖prof ξ‖ ^ 2) (Metric.closedBall 0 R))
    (hdiff_int : IntegrableOn (fun ξ ↦ ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
      EuclideanSpace ℝ (Fin n) → ℂ) ξ - prof ξ‖ ^ 2) (Metric.closedBall 0 R))
    (hlow_prof : C_low * ‖dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖prof ξ‖ ^ 2)
    (hup_err : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
        prof ξ‖ ^ 2 ≤ C_err * D * t ^ (-(n : ℝ)))
    (hdom : dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 →
      C_err * D * t ^ (-(n : ℝ)) ≤
        (1 / 4 : ℝ) * C_low * ‖dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖ ^ 2 *
          t ^ (2 - (n : ℝ))) :
    Real.sqrt ((2 * π) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * C_low) *
        ‖dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)‖ * t ^ (1 - (n : ℝ) / 2) ≤
      ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  by_cases hP : dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) = 0
  · simp only [hP, norm_zero, mul_zero, zero_mul]; exact norm_nonneg _
  · let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
    have hwF_int : Integrable (fun ξ : E ↦ ‖wF ξ‖ ^ 2) volume :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    have hS_le : ∫ ξ in Metric.closedBall (0 : E) R, ‖wF ξ‖ ^ 2 ≤ ∫ ξ : E, ‖wF ξ‖ ^ 2 :=
      setIntegral_le_integral hwF_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hhalf := setIntegral_norm_sq_ge_half_sub hwF_int.integrableOn hprof_int hdiff_int
    have hdom' := hdom hP
    have hlow_F : (1 / 4 : ℝ) * C_low * ‖dataMass (u₁ : E → ℂ)‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
        ∫ ξ : E, ‖wF ξ‖ ^ 2 := by
      linarith [hhalf, hlow_prof, hup_err, hdom', hS_le]
    let C₁ := Real.sqrt ((2 * π) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * C_low)
    have hnorm_sq : (C₁ * ‖dataMass (u₁ : E → ℂ)‖ * t ^ (1 - (n : ℝ) / 2)) ^ 2 ≤
        ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ^ 2 := by
      have hC₁_sq : C₁ ^ 2 = (2 * π) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * C_low :=
        Real.sq_sqrt (by positivity)
      have ht_sq : (t ^ (1 - (n : ℝ) / 2)) ^ 2 = t ^ (2 - (n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul htpos.le]; congr 1; ring
      rw [mul_pow, mul_pow, hC₁_sq, ht_sq, norm_sq_h1ToLp_waveSol_eq n μ u₀ u₁ t]
      calc
        (2 * π) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * C_low * ‖dataMass (u₁ : E → ℂ)‖ ^ 2 *
              t ^ (2 - (n : ℝ)) =
            (2 * π) ^ (-(n : ℝ)) *
              ((1 / 4 : ℝ) * C_low * ‖dataMass (u₁ : E → ℂ)‖ ^ 2 * t ^ (2 - (n : ℝ))) := by ring
        _ ≤ (2 * π) ^ (-(n : ℝ)) * ∫ ξ : E, ‖wF ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlow_F (Real.rpow_nonneg Real.two_pi_pos.le _)
    have hsqrt := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-! ### Section 4 (`μ > 2`): Supercritical Leading-Term Bounds and **Theorem 1.4** -/

private lemma nuDiffProfile_ball_bounds_of_root_bounds {n : ℕ} (hn : 1 ≤ n) {μ δ₁ c d : ℝ}
    (hμ : 2 < μ) (hδ₁ : δ₁ ∈ Set.Ioc 0 (dampingThreshold μ)) (hc : 0 < c) (hd : 0 < d)
    (hbounds : ∀ r ∈ Set.Icc 0 δ₁,
      (c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r ∧
        charRootPlus μ r - charRootMinus μ r ≤ d * Real.log (1 + r)) ∧
      (-d * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -c * r) ∧
      (-d * Real.log (1 + r) ≤ charRootMinus μ r ∧
        charRootMinus μ r ≤ -c * Real.log (1 + r))) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2)
        (Metric.closedBall 0 δ₁) ∧
      C₁ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
          ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
        ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ C₂ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hδ₁_pos : 0 < δ₁ := hδ₁.1
  have hδ₁_lt : δ₁ < dampingThreshold μ := by
    have hc_log : c * Real.log (1 + δ₁) ≤ Real.sqrt (charDiscrim μ δ₁) := by
      simpa [charRootPlus_sub_charRootMinus] using (hbounds δ₁ ⟨hδ₁_pos.le, le_rfl⟩).1.1
    have hD_pos : 0 < charDiscrim μ δ₁ :=
      Real.sqrt_pos.mp (lt_of_lt_of_le (mul_pos hc (Real.log_pos (by linarith))) hc_log)
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hgt
    · have hz : charDiscrim μ (dampingThreshold μ) = 0 := by
        rw [charDiscrim_eq_mul, dampingThreshold_spec hμ, zero_mul]
      linarith
    · exact absurd hD_pos (not_lt_of_gt (charDiscrim_neg_of_threshold_lt hμ hgt))
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  obtain ⟨C_exp, hC_exp, hIoc⟩ := integral_Ioc_exp_neg_mul_rpow_le
    (p := ((n - 1 : ℕ) : ℝ)) (by linarith : (-1 : ℝ) < ((n - 1 : ℕ) : ℝ))
    (by positivity : 0 < 2 * c) hδ₁_pos
  obtain ⟨γ₀, hγ₀, hexp_low⟩ := one_sub_exp_neg_div_bounds.2 (by norm_num : (0 : ℝ) < 1)
  let t₀ := 1 / (d * δ₁)
  have ht₀ : 0 < t₀ := by positivity
  let C₁ : ℝ := surfaceArea n / n * (γ₀ ^ 2 * Real.exp (-2) / d ^ n)
  let C₂ : ℝ := surfaceArea n * C_exp
  have hS : 0 < surfaceArea n := surfaceArea_pos hn
  refine ⟨C₁, by positivity, C₂, by positivity, t₀, ht₀, fun t ht P₁ ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hint_nu : IntegrableOn (fun ξ : E ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2)
      (Metric.closedBall 0 δ₁) :=
    ((memLp_nuDiffProfile hμ htpos.le P₁).integrable_norm_pow two_ne_zero).integrableOn
  refine ⟨hint_nu, ?_, ?_⟩
  · let R : ℝ := 1 / (d * t)
    have hR_le : R ≤ δ₁ := by
      dsimp only [R]
      rw [div_le_iff₀ (mul_pos hd htpos)]
      have h1 := mul_le_mul_of_nonneg_left ht (mul_pos hd hδ₁_pos).le
      dsimp only [t₀] at h1
      have hne : d * δ₁ ≠ 0 := (mul_pos hd hδ₁_pos).ne'
      calc
        1 = (d * δ₁) * (1 / (d * δ₁)) := by field_simp
        _ ≤ d * δ₁ * t := h1
        _ = δ₁ * (d * t) := by ring
    have hpt_low : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) R) : Measure E),
        t ^ 2 * (γ₀ ^ 2 * Real.exp (-2)) * ‖P₁‖ ^ 2 ≤ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean n hn),
        ae_restrict_mem measurableSet_closedBall] with ξ hne0 hξR
      rw [mem_closedBall_zero_iff] at hξR
      have hrpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
      have hrδ₁ : ‖ξ‖ ∈ Set.Icc 0 δ₁ := ⟨hrpos.le, hξR.trans hR_le⟩
      have hr_lt : ‖ξ‖ < dampingThreshold μ := hrδ₁.2.trans_lt hδ₁_lt
      have hdiff_pos : 0 < charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖ := by
        have hlog : 0 < Real.log (1 + ‖ξ‖) := Real.log_pos (by linarith)
        exact lt_of_lt_of_le (mul_pos hc hlog) (hbounds ‖ξ‖ hrδ₁).1.1
      have hx_pos : 0 < (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t := mul_pos hdiff_pos htpos
      have hx_le : (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t ≤ 1 := by
        calc
          (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t ≤ d * Real.log (1 + ‖ξ‖) * t :=
            mul_le_mul_of_nonneg_right (hbounds ‖ξ‖ hrδ₁).1.2 htpos.le
          _ ≤ d * ‖ξ‖ * t := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_one_add_le_self hrpos.le) hd.le) htpos.le
          _ ≤ d * R * t := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hξR hd.le) htpos.le
          _ = 1 := by dsimp only [R]; field_simp
      have hfrac_ge : γ₀ ≤
          (1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
            ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t) := by
        rw [le_div_iff₀ hx_pos]
        exact hexp_low _ ⟨hx_pos, hx_le⟩
      have hexp_ge : Real.exp (-1) ≤ Real.exp (charRootPlus μ ‖ξ‖ * t) := by
        rw [Real.exp_le_exp]
        have h1 : -d * ‖ξ‖ ≤ charRootPlus μ ‖ξ‖ := (hbounds ‖ξ‖ hrδ₁).2.1.1
        have h2 : -(1 : ℝ) ≤ -d * ‖ξ‖ * t := by
          have hdt : d * ‖ξ‖ * t ≤ 1 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξR hd.le) htpos.le
            dsimp only [R] at this
            rwa [show d * (1 / (d * t)) * t = 1 by field_simp] at this
          linarith
        linarith [mul_le_mul_of_nonneg_right h1 htpos.le]
      have hfac : (Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
            (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) =
          t * Real.exp (charRootPlus μ ‖ξ‖ * t) *
            ((1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
              ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) := by
        have hrew : Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t) =
            Real.exp (charRootPlus μ ‖ξ‖ * t) *
              (1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hrew]; field_simp
      have hval_ge : t * γ₀ * Real.exp (-1) ≤
          |(Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
            (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖)| := by
        have hnonneg : 0 ≤ t * Real.exp (charRootPlus μ ‖ξ‖ * t) *
            ((1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
              ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) :=
          mul_nonneg (mul_nonneg htpos.le (Real.exp_pos _).le)
            (div_nonneg (one_sub_exp_neg_pos hx_pos).le hx_pos.le)
        rw [hfac, abs_of_nonneg hnonneg]
        calc
          t * γ₀ * Real.exp (-1) = (t * Real.exp (-1)) * γ₀ := by ring
          _ ≤ (t * Real.exp (charRootPlus μ ‖ξ‖ * t)) *
              ((1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
                ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge htpos.le) hfrac_ge hγ₀.le (by positivity)
      rw [nuDiffProfile_eq_of_lt μ t P₁ hrpos hr_lt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnorm_ge : t * γ₀ * Real.exp (-1) * ‖P₁‖ ≤
          |(Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
            (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖)| * ‖P₁‖ :=
        mul_le_mul_of_nonneg_right hval_ge (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hexp2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
        rw [sq, ← Real.exp_add]; norm_num
      refine hsq.trans_eq' ?_
      rw [mul_pow, mul_pow, mul_pow, hexp2]; ring
    exact closedBall_rpow_lower_of_ae hn hd htpos hR_le P₁ hint_nu hpt_low
  · obtain ⟨hint_exp, hle_exp⟩ := hIoc t htpos
    have hint_rad : IntegrableOn
        (fun ξ : E ↦ t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * c * t * ‖ξ‖)) (Metric.closedBall 0 δ₁) := by
      rw [integrableOn_radial_closedBall_iff hn
        (fun r ↦ t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * c * t * r)) δ₁]
      refine IntegrableOn.congr_fun (hint_exp.const_mul (t ^ 2 * ‖P₁‖ ^ 2))
        (fun r _ ↦ ?_) measurableSet_Ioc
      rw [← Real.rpow_natCast r (n - 1)]; ring_nf
    have hpt_up : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) δ₁) : Measure E),
        ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * c * t * ‖ξ‖) := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean n hn),
        ae_restrict_mem measurableSet_closedBall] with ξ hne0 hξδ₁
      rw [mem_closedBall_zero_iff] at hξδ₁
      have hrpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
      have hrδ₁ : ‖ξ‖ ∈ Set.Icc 0 δ₁ := ⟨hrpos.le, hξδ₁⟩
      have hr_lt : ‖ξ‖ < dampingThreshold μ := hξδ₁.trans_lt hδ₁_lt
      have hdiff_pos : 0 < charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖ := by
        have hlog : 0 < Real.log (1 + ‖ξ‖) := Real.log_pos (by linarith)
        exact lt_of_lt_of_le (mul_pos hc hlog) (hbounds ‖ξ‖ hrδ₁).1.1
      have hx_pos : 0 < (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t := mul_pos hdiff_pos htpos
      have hfrac_le : (1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
            ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t) ≤ 1 :=
        (div_le_one hx_pos).mpr (one_sub_exp_neg_div_bounds.1 hx_pos).2
      have hexp_le : Real.exp (charRootPlus μ ‖ξ‖ * t) ≤ Real.exp (-c * t * ‖ξ‖) := by
        rw [Real.exp_le_exp]
        have h1 : charRootPlus μ ‖ξ‖ ≤ -c * ‖ξ‖ := (hbounds ‖ξ‖ hrδ₁).2.1.2
        linarith [mul_le_mul_of_nonneg_right h1 htpos.le]
      have hfac : (Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
            (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) =
          t * Real.exp (charRootPlus μ ‖ξ‖ * t) *
            ((1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
              ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) := by
        have hrew : Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t) =
            Real.exp (charRootPlus μ ‖ξ‖ * t) *
              (1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hrew]; field_simp
      have hval_le : |(Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
            (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖)| ≤ t * Real.exp (-c * t * ‖ξ‖) := by
        have hnonneg : 0 ≤ t * Real.exp (charRootPlus μ ‖ξ‖ * t) *
            ((1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
              ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) :=
          mul_nonneg (mul_nonneg htpos.le (Real.exp_pos _).le)
            (div_nonneg (one_sub_exp_neg_pos hx_pos).le hx_pos.le)
        rw [hfac, abs_of_nonneg hnonneg]
        calc
          t * Real.exp (charRootPlus μ ‖ξ‖ * t) *
              ((1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) /
                ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) ≤
              (t * Real.exp (-c * t * ‖ξ‖)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le htpos.le) hfrac_le
              (div_nonneg (one_sub_exp_neg_pos hx_pos).le hx_pos.le) (by positivity)
          _ = t * Real.exp (-c * t * ‖ξ‖) := mul_one _
      rw [nuDiffProfile_eq_of_lt μ t P₁ hrpos hr_lt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right hval_le (norm_nonneg P₁)
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have hexp2 : Real.exp (-c * t * ‖ξ‖) ^ 2 = Real.exp (-2 * c * t * ‖ξ‖) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact hsq.trans_eq (by rw [mul_pow, mul_pow, hexp2]; ring)
    have hmono := integral_mono_ae hint_nu hint_rad hpt_up
    have hrad_eq : ∫ ξ in Metric.closedBall (0 : E) δ₁,
          t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * c * t * ‖ξ‖) =
        surfaceArea n * (t ^ 2 * ‖P₁‖ ^ 2 *
          ∫ r in Set.Ioc 0 δ₁, Real.exp (-(2 * c) * t * r) * r ^ ((n - 1 : ℕ) : ℝ)) := by
      rw [integral_radial_closedBall_eq hn
        (fun r ↦ t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * c * t * r)) hδ₁_pos.le]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [← Real.rpow_natCast r (n - 1)]; ring_nf
    rw [hrad_eq] at hmono
    calc
      ∫ ξ in Metric.closedBall (0 : E) δ₁, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤
          surfaceArea n * (t ^ 2 * ‖P₁‖ ^ 2 *
            ∫ r in Set.Ioc 0 δ₁, Real.exp (-(2 * c) * t * r) * r ^ ((n - 1 : ℕ) : ℝ)) := hmono
      _ ≤ surfaceArea n * (t ^ 2 * ‖P₁‖ ^ 2 * (C_exp * t ^ (-(((n - 1 : ℕ) : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_exp (by positivity)) hS.le
      _ = C₂ * ‖P₁‖ ^ 2 * (t ^ (2 : ℝ) * t ^ (-(n : ℝ))) := by
        rw [hn1, Real.rpow_two]; dsimp only [C₂]; ring
      _ = C₂ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by rw [rpow_two_sub_nat_eq htpos n]

/-- Two-sided `t ^ (2 - n)` asymptotic estimates for
`I₀(t) = ∫_{‖ξ‖ ≤ δ₁} ‖nuDiffProfile μ t P₁ ξ‖²` in the supercritical regime `μ > 2`. -/
theorem nuDiffProfile_ball_bounds {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    ∃ δ₁ ∈ Set.Ioc 0 (dampingThreshold μ), ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2)
        (Metric.closedBall 0 δ₁) ∧
      C₁ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
          ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
        ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ C₂ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
  obtain ⟨δ₁, hδ₁, c, hc, d, hd, _, _, hbounds, _⟩ := supercritical_lowFreq_package hn hμ
  obtain ⟨C₁, hC₁, C₂, hC₂, t₀, ht₀, hbd⟩ :=
    nuDiffProfile_ball_bounds_of_root_bounds hn hμ hδ₁ hc hd hbounds
  exact ⟨δ₁, hδ₁, C₁, hC₁, C₂, hC₂, t₀, ht₀, hbd⟩

private lemma supercritical_upper_bound_calc {n : ℕ} {t : ℝ} (htpos : 0 < t) (ht1 : 1 ≤ t)
    {U₀ D₀ U₁ D₁ N₁ P₁_norm : ℝ} (hU₀ : 0 ≤ U₀) (hD₀ : 0 ≤ D₀) (hU₁ : 0 ≤ U₁)
    (hD₁ : 0 ≤ D₁) (hN₁ : 0 ≤ N₁) (hP₁_nn : 0 ≤ P₁_norm)
    (hP₁_le : P₁_norm ≤ D₁) (hN₁_le : N₁ ≤ D₁)
    {C_err C_upI C_mw K_mw α_mw C_hi K_hi α_hi C₂ sol_norm : ℝ}
    (hC_err : 0 ≤ C_err) (hC_upI : 0 ≤ C_upI) (hC_mw : 0 ≤ C_mw)
    (hC_hi : 0 ≤ C_hi) (hC₂ : 0 ≤ C₂) (hsol_nn : 0 ≤ sol_norm)
    (hC₂_sq : C₂ ^ 2 = (2 * π) ^ (-(n : ℝ)) *
      (2 * C_err + 2 * C_upI + C_mw * K_mw + C_hi * K_hi))
    {I_err I_nu I_mid I_ext I_w : ℝ}
    (hsol_sq : sol_norm ^ 2 = (2 * π) ^ (-(n : ℝ)) * I_w)
    (hsplit : I_w ≤ 2 * I_err + 2 * I_nu + I_mid + I_ext)
    (hbd_err : I_err ≤ C_err * (D₀ ^ 2 + D₁ ^ 2) * t ^ (-(n : ℝ)))
    (hup_I0 : I_nu ≤ C_upI * P₁_norm ^ 2 * t ^ (2 - (n : ℝ)))
    (hbd_mw : I_mid ≤ C_mw * (U₀ ^ 2 + U₁ ^ 2) * Real.exp (-α_mw * t))
    (hbd_hi : I_ext ≤ C_hi * (D₀ ^ 2 + N₁ ^ 2) * Real.exp (-α_hi * t))
    (hexp_mw : Real.exp (-α_mw * t) ≤ K_mw * t ^ (2 - (n : ℝ)))
    (hexp_hi : Real.exp (-α_hi * t) ≤ K_hi * t ^ (2 - (n : ℝ))) :
    sol_norm ≤ C₂ * (U₀ + D₀ + U₁ + D₁) * t ^ (1 - (n : ℝ) / 2) := by
  let N_sum : ℝ := U₀ + D₀ + U₁ + D₁
  have hN_sum : 0 ≤ N_sum := by positivity
  have hsum_err : D₀ ^ 2 + D₁ ^ 2 ≤ N_sum ^ 2 := by
    have hnn : 0 ≤ U₀ ^ 2 + U₁ ^ 2 + 2 * (U₀ * D₀ + U₀ * U₁ + U₀ * D₁ + D₀ * U₁ +
        D₀ * D₁ + U₁ * D₁) := by positivity
    linarith [show N_sum ^ 2 - (D₀ ^ 2 + D₁ ^ 2) =
      U₀ ^ 2 + U₁ ^ 2 + 2 * (U₀ * D₀ + U₀ * U₁ + U₀ * D₁ + D₀ * U₁ + D₀ * D₁ + U₁ * D₁) by
        dsimp only [N_sum]; ring]
  have hsum_P₁ : P₁_norm ^ 2 ≤ N_sum ^ 2 :=
    (pow_le_pow_left₀ hP₁_nn hP₁_le 2).trans ((le_add_of_nonneg_left (sq_nonneg D₀)).trans hsum_err)
  have hsum_mw : U₀ ^ 2 + U₁ ^ 2 ≤ N_sum ^ 2 := by
    have hnn : 0 ≤ D₀ ^ 2 + D₁ ^ 2 + 2 * (U₀ * D₀ + U₀ * U₁ + U₀ * D₁ + D₀ * U₁ +
        D₀ * D₁ + U₁ * D₁) := by positivity
    linarith [show N_sum ^ 2 - (U₀ ^ 2 + U₁ ^ 2) =
      D₀ ^ 2 + D₁ ^ 2 + 2 * (U₀ * D₀ + U₀ * U₁ + U₀ * D₁ + D₀ * U₁ + D₀ * D₁ + U₁ * D₁) by
        dsimp only [N_sum]; ring]
  have hsum_hi : D₀ ^ 2 + N₁ ^ 2 ≤ N_sum ^ 2 := by
    have hN₁_sq : N₁ ^ 2 ≤ D₁ ^ 2 := pow_le_pow_left₀ hN₁ hN₁_le 2
    linarith
  have ht_neg_le : t ^ (-(n : ℝ)) ≤ t ^ (2 - (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have ht_pow_nn : 0 ≤ t ^ (2 - (n : ℝ)) := Real.rpow_nonneg htpos.le _
  have h1 : 2 * I_err ≤ 2 * C_err * N_sum ^ 2 * t ^ (2 - (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hbd_err zero_le_two).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsum_err hC_err)
        ht_neg_le (Real.rpow_nonneg htpos.le _) (by positivity)) zero_le_two).trans_eq (by ring))
  have h2 : 2 * I_nu ≤ 2 * C_upI * N_sum ^ 2 * t ^ (2 - (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hup_I0 zero_le_two).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_P₁ hC_upI) ht_pow_nn) zero_le_two).trans_eq (by ring))
  have h3 : I_mid ≤ C_mw * K_mw * N_sum ^ 2 * t ^ (2 - (n : ℝ)) :=
    hbd_mw.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsum_mw hC_mw) hexp_mw
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
  have h4 : I_ext ≤ C_hi * K_hi * N_sum ^ 2 * t ^ (2 - (n : ℝ)) :=
    hbd_hi.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsum_hi hC_hi) hexp_hi
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
  have hIw : I_w ≤ (2 * C_err + 2 * C_upI + C_mw * K_mw + C_hi * K_hi) * N_sum ^ 2 *
      t ^ (2 - (n : ℝ)) := by linarith [hsplit, h1, h2, h3, h4]
  have ht_sq : (t ^ (1 - (n : ℝ) / 2)) ^ 2 = t ^ (2 - (n : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul htpos.le]; congr 1; ring
  have htot_sq : sol_norm ^ 2 ≤ (C₂ * N_sum * t ^ (1 - (n : ℝ) / 2)) ^ 2 := by
    rw [hsol_sq, mul_pow, mul_pow, hC₂_sq, ht_sq]
    exact (mul_le_mul_of_nonneg_left hIw (Real.rpow_nonneg Real.two_pi_pos.le _)).trans_eq
      (by ring)
  have hsqrt := Real.sqrt_le_sqrt htot_sq
  rwa [Real.sqrt_sq hsol_nn, Real.sqrt_sq (by positivity)] at hsqrt

/-- Supercritical (`μ > 2`, `n ≥ 1`) optimal two-sided `L²` decay/growth bounds: with initial data
`u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and `u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, the mild solution satisfies
`C₁ ‖P₁‖ t^{1 - n/2} ≤ ‖u(t, ·)‖_{L²} ≤`
`C₂ (‖u₀‖_{L²} + ‖u₀‖_{L¹} + ‖u₁‖_{L²} + ‖u₁‖_{1,1}) t^{1 - n/2}` for sufficiently large `t`. -/
theorem theorem_1_4_supercritical_optimal {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁ * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
              C₂ * (‖h1ToLp n u₀‖ + (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
                ‖u₁‖ + weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)) *
                  t ^ (1 - (n : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  obtain ⟨δ₁, hδ₁, c, hc, d, hd, C_err, hC_err, hbounds, hlow_err⟩ :=
    supercritical_lowFreq_package hn hμ
  obtain ⟨C_lowI, hC_lowI, C_upI, hC_upI, t_I, ht_I, hI0⟩ :=
    nuDiffProfile_ball_bounds_of_root_bounds hn hμ hδ₁ hc hd hbounds
  obtain ⟨C_mw, hC_mw, α_mw, hα_mw, hmw⟩ := middleFreq_wave_decay (n := n) hμ hδ₁.1
  obtain ⟨C_hi, hC_hi, α_hi, hα_hi, t_hi, ht_hi, hhi⟩ := lemma33_highFreq_decay hn hμ
  obtain ⟨K_mw, hK_mw, hmw_poly⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := (n : ℝ) - 2) hα_mw
  obtain ⟨K_hi, hK_hi, hhi_poly⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := (n : ℝ) - 2) hα_hi
  let C_sq_up : ℝ := (2 * π) ^ (-(n : ℝ)) *
    (2 * C_err + 2 * C_upI + C_mw * K_mw + C_hi * K_hi)
  let C₁ : ℝ := Real.sqrt ((2 * π) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * C_lowI)
  let C₂ : ℝ := Real.sqrt C_sq_up
  refine ⟨C₁, Real.sqrt_pos.mpr (by positivity), C₂, Real.sqrt_pos.mpr (by positivity),
    fun u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hu₁_L1 : Integrable (u₁ : E → ℂ) volume :=
    integrable_of_integrable_weightedL1 (Lp.aestronglyMeasurable u₁) hu₁
  let P₁ := dataMass (u₁ : E → ℂ)
  let U₀ := ‖h1ToLp n u₀‖
  let D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  let U₁ := ‖u₁‖
  let D₁ := weightedL1Norm (u₁ : E → ℂ)
  let N₁ := ∫ x, ‖(u₁ : E → ℂ) x‖
  have hU₀ : 0 ≤ U₀ := norm_nonneg _
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hU₁ : 0 ≤ U₁ := norm_nonneg _
  have hD₁ : 0 ≤ D₁ := weightedL1Norm_nonneg _
  have hN₁ : 0 ≤ N₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let t_base : ℝ := max (max t_I t_hi) 1
  obtain ⟨t₀, ht₀_base, ht₀_one, ht₀_dom⟩ := choose_t0_for_lower_bound n hC_lowI hC_err.le
    (add_nonneg (sq_nonneg D₀) (sq_nonneg D₁)) t_base P₁
  refine ⟨t₀, by linarith, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ht₀_one.trans ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htI_le : t_I ≤ t :=
    ((le_max_left t_I t_hi).trans (le_max_left _ 1)).trans (ht₀_base.trans ht)
  have hthi_le : t_hi ≤ t :=
    ((le_max_right t_I t_hi).trans (le_max_left _ 1)).trans (ht₀_base.trans ht)
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  have hwF_int : Integrable (fun ξ : E ↦ ‖wF ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  obtain ⟨hint_err, hbd_err⟩ := hlow_err t htpos u₀ u₁ hu₀ hu₁
  obtain ⟨hint_I0, hlow_I0, hup_I0⟩ := hI0 t htI_le P₁
  obtain ⟨_, hbd_mw⟩ := hmw t htpos.le u₀ u₁
  obtain ⟨_, hbd_hi⟩ := hhi t hthi_le u₀ u₁ hu₀ hu₁_L1
  constructor
  · exact norm_wave_sub_profile_l2_lower htpos u₀ u₁ hC_lowI hint_I0 hint_err
      hlow_I0 hbd_err (ht₀_dom t ht)
  · have hball_w : ∫ ξ in Metric.closedBall (0 : E) δ₁, ‖wF ξ‖ ^ 2 ≤
        2 * (∫ ξ in Metric.closedBall (0 : E) δ₁, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2) +
          2 * ∫ ξ in Metric.closedBall (0 : E) δ₁, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 := by
      have hdom : IntegrableOn (fun ξ : E ↦
          2 * ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 + 2 * ‖nuDiffProfile μ t P₁ ξ‖ ^ 2)
          (Metric.closedBall 0 δ₁) := (hint_err.const_mul 2).add (hint_I0.const_mul 2)
      have hmono := integral_mono hwF_int.integrableOn hdom fun ξ ↦
        norm_sq_le_two_add (nuDiffProfile μ t P₁ ξ) (wF ξ)
      rwa [integral_add (hint_err.const_mul 2) (hint_I0.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
    have hsplit : ∫ ξ : E, ‖wF ξ‖ ^ 2 ≤
        2 * (∫ ξ in Metric.closedBall (0 : E) δ₁, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2) +
          2 * (∫ ξ in Metric.closedBall (0 : E) δ₁, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2) +
          (∫ ξ in {ξ : E | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ}, ‖wF ξ‖ ^ 2) +
          ∫ ξ in {ξ : E | δ ≤ ‖ξ‖}, ‖wF ξ‖ ^ 2 := by
      linarith [three_region_integral_eq hn hδ₁.2 hwF_int, hball_w]
    have hexp_mw : Real.exp (-α_mw * t) ≤ K_mw * t ^ (2 - (n : ℝ)) := by
      have h := hmw_poly t ht1; rwa [Real.rpow_zero, one_mul, neg_sub] at h
    have hexp_hi : Real.exp (-α_hi * t) ≤ K_hi * t ^ (2 - (n : ℝ)) := by
      have h := hhi_poly t ht1; rwa [Real.rpow_zero, one_mul, neg_sub] at h
    exact supercritical_upper_bound_calc htpos ht1 hU₀ hD₀ hU₁ hD₁ hN₁ (norm_nonneg P₁)
      (norm_dataMass_le_weightedL1 hu₁)
      (integral_norm_le_weightedL1Norm (Lp.aestronglyMeasurable u₁) hu₁)
      hC_err.le hC_upI.le hC_mw.le hC_hi.le (Real.sqrt_nonneg _)
      (norm_nonneg _) (Real.sq_sqrt (by positivity))
      (norm_sq_h1ToLp_waveSol_eq n μ u₀ u₁ t) hsplit
      hbd_err hup_I0 hbd_mw hbd_hi hexp_mw hexp_hi

/-! ### Section 5 (`0 < μ < 2`): High-Frequency Tail, **Lemma 5.1**, and **Theorem 1.2** -/

/-- High-frequency exponential decay for `chiProfile` on `{ξ | η ≤ ‖ξ‖}` (`0 < μ < 2`,
`η > 0`). -/
theorem chiProfile_highFreq_decay {n : ℕ} (hn : 1 ≤ n) {μ η : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hη : 0 < η) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖chiProfile μ t P₁ ξ‖ ^ 2)
        {ξ | η ≤ ‖ξ‖} ∧
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | η ≤ ‖ξ‖}, ‖chiProfile μ t P₁ ξ‖ ^ 2 ≤
        C * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by
  have h4μ : 0 < 4 - μ ^ 2 := by nlinarith
  let K : ℝ := (2 / (η * Real.sqrt (4 - μ ^ 2))) ^ 2
  refine profile_highFreq_decay_of_bound hn hμ0 hη (by positivity : 0 < K) (chiProfile μ)
    (fun t P₁ ↦ (measurable_chiProfile μ t P₁).aestronglyMeasurable.norm.pow 2)
    fun t P₁ ξ hξ ↦ ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_chiProfile_highFreq_le hμ0.le hμ2 hη t P₁ hξ) 2
  have hpow : ((1 + ‖ξ‖) ^ (-(t * μ / 2))) ^ 2 = (1 + ‖ξ‖) ^ (-μ * t) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  exact hsq.trans_eq (by rw [mul_pow, mul_pow, hpow]; simp only [K]; ring)

/-- Subcritical (`0 < μ < 2`, `n ≥ 1`) two-sided low-frequency profile integral bounds:
`C₁ ‖P₁‖² t^{2 - n} ≤ ∫_{‖ξ‖ ≤ 1} ‖chiProfile μ t P₁ ξ‖² dξ ≤ C₂ ‖P₁‖² t^{2 - n}` for `t ≥ t₀`.
-/
theorem lemma51_chiProfile_lowFreq {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖chiProfile μ t P₁ ξ‖ ^ 2)
        (Metric.closedBall 0 1) ∧
      C₁ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖chiProfile μ t P₁ ξ‖ ^ 2 ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖chiProfile μ t P₁ ξ‖ ^ 2 ≤ C₂ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : ℝ := Real.sqrt (4 - μ ^ 2) / 2
  have h4μ : 0 < 4 - μ ^ 2 := by nlinarith
  have hγ : 0 < γ := div_pos (Real.sqrt_pos.mpr h4μ) two_pos
  obtain ⟨C_low, hC_low, _, _, _, _, _, _, hlow_rad, _⟩ :=
    radial_one_add_rpow_ball_and_ext hn hμ0 one_pos (by norm_num : (-1 : ℝ) < 0)
  let t₀ := 1 / γ
  have ht₀ : 0 < t₀ := one_div_pos.mpr hγ
  have hS : 0 < surfaceArea n := surfaceArea_pos hn
  let C₁ : ℝ := surfaceArea n / n * (γ ^ 2 / 4 * Real.exp (-μ / γ) / γ ^ n)
  refine ⟨C₁, by positivity, C_low, hC_low, t₀, ht₀, fun t ht P₁ ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖chiProfile μ t P₁ ξ‖ ^ 2) volume :=
    (measurable_chiProfile μ t P₁).aestronglyMeasurable.norm.pow 2
  obtain ⟨hint_rad, hle_rad⟩ := hlow_rad t htpos
  have hpt_up : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) 1) : Measure E),
      ‖chiProfile μ t P₁ ξ‖ ^ 2 ≤ t ^ 2 * ‖P₁‖ ^ 2 * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) := by
    filter_upwards with ξ
    have hbd := norm_chiProfile_le hμ0.le hμ2 htpos.le P₁ ξ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hpow : ((1 + ‖ξ‖) ^ (-(t * μ / 2))) ^ 2 = (1 + ‖ξ‖) ^ (-μ * t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, hpow]
    simp only [Real.rpow_zero, mul_one]; ring
  obtain ⟨hint_ball, hup_ball⟩ := integrableOn_and_setIntegral_le_mul hmeas (fun _ ↦ sq_nonneg _)
    (by positivity : 0 ≤ t ^ 2 * ‖P₁‖ ^ 2) hpt_up hint_rad hle_rad
  refine ⟨hint_ball, ?_, ?_⟩
  · let R : ℝ := 1 / (γ * t)
    have hR_le : R ≤ 1 := by
      dsimp only [R]
      rw [div_le_one (mul_pos hγ htpos)]
      have h1 := mul_le_mul_of_nonneg_left ht hγ.le
      dsimp only [t₀] at h1
      rwa [mul_one_div_cancel hγ.ne'] at h1
    have hpt_low : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) R) : Measure E),
        t ^ 2 * (γ ^ 2 / 4 * Real.exp (-μ / γ)) * ‖P₁‖ ^ 2 ≤ ‖chiProfile μ t P₁ ξ‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean n hn),
        ae_restrict_mem measurableSet_closedBall] with ξ hne0 hξR
      rw [mem_closedBall_zero_iff] at hξR
      have hrpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
      have hx_pos : 0 < γ * t * ‖ξ‖ := by positivity
      have hx_le : γ * t * ‖ξ‖ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hξR (mul_pos hγ htpos).le
        dsimp only [R] at h1
        rwa [mul_one_div_cancel (mul_pos hγ htpos).ne'] at h1
      have hsin_ge : 1 / 2 ≤ Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) / (γ * t * ‖ξ‖) := by
        have heq : ‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t = γ * t * ‖ξ‖ := by dsimp only [γ]; ring
        rw [heq]
        exact half_le_sin_div_of_Ioc hx_pos hx_le
      have hrad_pos : 0 < 4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 :=
        lt_of_lt_of_le h4μ (by
          have hlog_nn : 0 ≤ Real.log (1 + ‖ξ‖) := Real.log_nonneg (by linarith)
          have hdiv_le : Real.log (1 + ‖ξ‖) / ‖ξ‖ ≤ 1 :=
            (div_le_one hrpos).mpr (log_one_add_le_self hrpos.le)
          have hmu_le : μ * Real.log (1 + ‖ξ‖) / ‖ξ‖ ≤ μ := by
            rw [mul_div_assoc]; exact mul_le_of_le_one_right hμ0.le hdiv_le
          have hsq : (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 ≤ μ ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (mul_nonneg hμ0.le hlog_nn) hrpos.le) hmu_le 2
          linarith)
      have hsqrt_le : Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2) ≤ 2 := by
        refine Real.sqrt_le_iff.mpr ⟨zero_le_two, ?_⟩
        linarith [sq_nonneg (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖)]
      have hden_ge :
          1 / ‖ξ‖ ≤ 2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) := by
        calc
          1 / ‖ξ‖ = 2 / (‖ξ‖ * 2) := by field_simp
          _ ≤ 2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) :=
            div_le_div_of_nonneg_left zero_le_two (mul_pos hrpos (Real.sqrt_pos.mpr hrad_pos))
              (mul_le_mul_of_nonneg_left hsqrt_le hrpos.le)
      have hsin_abs : (γ * t / 2) ≤
          2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) *
            |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| := by
        have h1 : γ * t * ‖ξ‖ / 2 ≤ Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) := by
          have := (le_div_iff₀ hx_pos).mp hsin_ge
          linarith
        have hpos_sin : 0 ≤ Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) := by linarith
        rw [abs_of_nonneg hpos_sin]
        calc
          γ * t / 2 = (1 / ‖ξ‖) * (γ * t * ‖ξ‖ / 2) := by field_simp
          _ ≤ 2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)) *
              Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t) :=
            mul_le_mul hden_ge h1 (by positivity) (by positivity)
      have hexp_ge : Real.exp (-(μ / (2 * γ))) ≤ (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by
        rw [Real.rpow_def_of_pos (by linarith [hrpos]), Real.exp_le_exp]
        have hlog := log_one_add_le_self hrpos.le
        have htξ : t * ‖ξ‖ ≤ 1 / γ := by
          have h1 := mul_le_mul_of_nonneg_left hξR htpos.le
          dsimp only [R] at h1
          have hrew : t * (1 / (γ * t)) = 1 / γ := by field_simp
          linarith
        have hmul : Real.log (1 + ‖ξ‖) * (t * μ / 2) ≤ μ / (2 * γ) := by
          calc
            Real.log (1 + ‖ξ‖) * (t * μ / 2) ≤ ‖ξ‖ * (t * μ / 2) :=
              mul_le_mul_of_nonneg_right hlog (by positivity)
            _ = (t * ‖ξ‖) * (μ / 2) := by ring
            _ ≤ (1 / γ) * (μ / 2) := mul_le_mul_of_nonneg_right htξ (by positivity)
            _ = μ / (2 * γ) := by ring
        linarith
      rw [chiProfile_eq_of_pos μ t P₁ hrpos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (div_nonneg zero_le_two (mul_pos hrpos (Real.sqrt_pos.mpr hrad_pos)).le)]
      have hnorm_ge : (γ * t / 2) * Real.exp (-(μ / (2 * γ))) * ‖P₁‖ ≤
          (1 + ‖ξ‖) ^ (-(t * μ / 2)) *
            (2 / (‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2))) *
            |Real.sin (‖ξ‖ * Real.sqrt (4 - μ ^ 2) / 2 * t)| * ‖P₁‖ := by
        rw [mul_assoc ((1 + ‖ξ‖) ^ (-(t * μ / 2)))]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul hexp_ge hsin_abs (by positivity) (Real.rpow_nonneg (by positivity) _))
          (norm_nonneg _)).trans_eq' (by ring)
      have hsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hexp2 : Real.exp (-(μ / (2 * γ))) ^ 2 = Real.exp (-μ / γ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      refine hsq.trans_eq' ?_
      rw [mul_pow, mul_pow, hexp2]; ring
    exact closedBall_rpow_lower_of_ae hn hγ htpos hR_le P₁ hint_ball hpt_low
  · have heq : t ^ 2 * ‖P₁‖ ^ 2 * (C_low * t ^ (-(0 + (n : ℝ)))) =
        C_low * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
      rw [zero_add, ← rpow_two_sub_nat_eq htpos n, Real.rpow_two]; ring
    exact hup_ball.trans_eq heq

private lemma osc_profile_optimal_decay {n : ℕ} (hn : 1 ≤ n) (μ : ℝ)
    (prof : ℝ → ℂ → EuclideanSpace ℝ (Fin n) → ℂ)
    (herr : ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ - prof t P₁ ξ‖ ^ 2) volume ∧
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ - prof t P₁ ξ‖ ^ 2 ≤
          C * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))))
    (hlow : ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖prof t P₁ ξ‖ ^ 2)
        (Metric.closedBall 0 1) ∧
      C₁ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖prof t P₁ ξ‖ ^ 2 ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖prof t P₁ ξ‖ ^ 2 ≤
        C₂ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)))
    (hhi : ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖prof t P₁ ξ‖ ^ 2) {ξ | 1 ≤ ‖ξ‖} ∧
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖ξ‖}, ‖prof t P₁ ξ‖ ^ 2 ≤
        C * ‖P₁‖ ^ 2 * Real.exp (-α * t)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ α > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁ * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
              C₂ * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) * t ^ (-(n : ℝ) / 2) +
                (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2) +
                ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * Real.exp (-α * t)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C_err, hC_err, t_err, _, herr_fn⟩ := herr
  obtain ⟨C_low, hC_low, C_up, _, t_low, _, hlow_fn⟩ := hlow
  obtain ⟨C_hi, _, α_hi, hα_hi, t_hi, _, hhi_fn⟩ := hhi
  let α := α_hi / 2
  have hα : 0 < α := by positivity
  let C_sq_up : ℝ := (2 * π) ^ (-(n : ℝ)) * max (2 * C_err) (max (2 * C_up) (2 * C_hi))
  let C₁ : ℝ := Real.sqrt ((2 * π) ^ (-(n : ℝ)) * (1 / 4 : ℝ) * C_low)
  let C₂ : ℝ := Real.sqrt C_sq_up
  refine ⟨C₁, Real.sqrt_pos.mpr (by positivity), C₂, Real.sqrt_pos.mpr (by positivity), α, hα,
    fun u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hD₁ : 0 ≤ D₁ := weightedL1Norm_nonneg _
  let t_base : ℝ := max (max t_err t_low) (max t_hi 1)
  obtain ⟨t₀, ht₀_base, ht₀_one, ht₀_dom⟩ := choose_t0_for_lower_bound n hC_low hC_err.le
    (add_nonneg (sq_nonneg D₁) (sq_nonneg D₀)) t_base P₁
  refine ⟨t₀, by linarith, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ht₀_one.trans ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hterr_le : t_err ≤ t :=
    ((le_max_left t_err t_low).trans (le_max_left _ _)).trans (ht₀_base.trans ht)
  have htlow_le : t_low ≤ t :=
    ((le_max_right t_err t_low).trans (le_max_left _ _)).trans (ht₀_base.trans ht)
  have hthi_le : t_hi ≤ t :=
    ((le_max_left t_hi 1).trans (le_max_right _ _)).trans (ht₀_base.trans ht)
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  have hwF_int : Integrable (fun ξ : E ↦ ‖wF ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  obtain ⟨hint_err, hbd_err⟩ := herr_fn t hterr_le u₀ u₁ hu₀ hu₁
  obtain ⟨hint_low, hlow_prof, hup_prof⟩ := hlow_fn t htlow_le P₁
  obtain ⟨hint_hi, hhi_prof⟩ := hhi_fn t hthi_le P₁
  constructor
  · have hbd_err_ball : ∫ ξ in Metric.closedBall (0 : E) 1,
          ‖wF ξ - prof t P₁ ξ‖ ^ 2 ≤ C_err * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) :=
      (setIntegral_le_integral hint_err (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
        hbd_err
    exact norm_wave_sub_profile_l2_lower htpos u₀ u₁ hC_low hint_low hint_err.integrableOn
      hlow_prof hbd_err_ball (ht₀_dom t ht)
  · have hint_prof : Integrable (fun ξ : E ↦ ‖prof t P₁ ξ‖ ^ 2) volume :=
      integrable_of_closedBall_union_exterior hint_low hint_hi
    have hsplit_w : ∫ ξ : E, ‖wF ξ‖ ^ 2 ≤
        2 * (∫ ξ : E, ‖wF ξ - prof t P₁ ξ‖ ^ 2) +
          2 * ((∫ ξ in Metric.closedBall (0 : E) 1, ‖prof t P₁ ξ‖ ^ 2) +
            ∫ ξ in {ξ : E | 1 ≤ ‖ξ‖}, ‖prof t P₁ ξ‖ ^ 2) := by
      have hdom : Integrable (fun ξ : E ↦
          2 * ‖wF ξ - prof t P₁ ξ‖ ^ 2 + 2 * ‖prof t P₁ ξ‖ ^ 2) volume :=
        (hint_err.const_mul 2).add (hint_prof.const_mul 2)
      have hmono := integral_mono hwF_int hdom fun ξ ↦ norm_sq_le_two_add (prof t P₁ ξ) (wF ξ)
      rw [integral_add (hint_err.const_mul 2) (hint_prof.const_mul 2), integral_const_mul,
        integral_const_mul, integral_univ_eq_closedBall_add_exterior hn 1 hint_prof] at hmono
      exact hmono
    let M := max (2 * C_err) (max (2 * C_up) (2 * C_hi))
    have hM1 : 2 * C_err ≤ M := le_max_left _ _
    have hM2 : 2 * C_up ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : 2 * C_hi ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    let S_sum := D₁ * t ^ (-(n : ℝ) / 2) + D₀ * t ^ (-(n : ℝ) / 2) +
      ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * Real.exp (-α * t)
    have hS_sq : (D₁ * t ^ (-(n : ℝ) / 2)) ^ 2 + (D₀ * t ^ (-(n : ℝ) / 2)) ^ 2 +
          (‖P₁‖ * t ^ (1 - (n : ℝ) / 2)) ^ 2 + (‖P₁‖ * Real.exp (-α * t)) ^ 2 =
        (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) + ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) +
          ‖P₁‖ ^ 2 * Real.exp (-α_hi * t) := by
      have ht1_sq : (t ^ (-(n : ℝ) / 2)) ^ 2 = t ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul htpos.le]; congr 1; ring
      have ht2_sq : (t ^ (1 - (n : ℝ) / 2)) ^ 2 = t ^ (2 - (n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul htpos.le]; congr 1; ring
      have hexp_sq : (Real.exp (-α * t)) ^ 2 = Real.exp (-α_hi * t) := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp only [α]; ring
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ht1_sq, ht2_sq, hexp_sq]; ring
    have hnorm_sq : ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ^ 2 ≤
        C_sq_up * ((D₁ * t ^ (-(n : ℝ) / 2)) ^ 2 + (D₀ * t ^ (-(n : ℝ) / 2)) ^ 2 +
          (‖P₁‖ * t ^ (1 - (n : ℝ) / 2)) ^ 2 + (‖P₁‖ * Real.exp (-α * t)) ^ 2) := by
      rw [norm_sq_h1ToLp_waveSol_eq n μ u₀ u₁ t, hS_sq]
      have htot : ∫ ξ : E, ‖wF ξ‖ ^ 2 ≤ M * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) +
          ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) + ‖P₁‖ ^ 2 * Real.exp (-α_hi * t)) := by
        calc
          ∫ ξ : E, ‖wF ξ‖ ^ 2 ≤
              2 * (C_err * (D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) +
                2 * (C_up * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) +
                  C_hi * ‖P₁‖ ^ 2 * Real.exp (-α_hi * t)) := by
            linarith [hsplit_w, hbd_err, hup_prof, hhi_prof]
          _ = (2 * C_err) * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) +
                (2 * C_up) * (‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ))) +
                (2 * C_hi) * (‖P₁‖ ^ 2 * Real.exp (-α_hi * t)) := by ring
          _ ≤ M * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ))) +
                M * (‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ))) +
                M * (‖P₁‖ ^ 2 * Real.exp (-α_hi * t)) := by gcongr
          _ = M * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) + ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) +
                ‖P₁‖ ^ 2 * Real.exp (-α_hi * t)) := by ring
      calc
        (2 * π) ^ (-(n : ℝ)) * ∫ ξ : E, ‖wF ξ‖ ^ 2 ≤
            (2 * π) ^ (-(n : ℝ)) * (M * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) +
              ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) + ‖P₁‖ ^ 2 * Real.exp (-α_hi * t))) :=
          mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg Real.two_pi_pos.le _)
        _ = C_sq_up * ((D₁ ^ 2 + D₀ ^ 2) * t ^ (-(n : ℝ)) + ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) +
              ‖P₁‖ ^ 2 * Real.exp (-α_hi * t)) := by dsimp only [C_sq_up, M]; ring
    have hsqrt := Real.sqrt_le_sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
    have hrad := sqrt_sum_four_le
      (mul_nonneg hD₁ (Real.rpow_nonneg htpos.le (-(n : ℝ) / 2)))
      (mul_nonneg hD₀ (Real.rpow_nonneg htpos.le (-(n : ℝ) / 2)))
      (mul_nonneg (norm_nonneg P₁) (Real.rpow_nonneg htpos.le (1 - (n : ℝ) / 2)))
      (mul_nonneg (norm_nonneg P₁) (Real.exp_pos (-α * t)).le)
    calc
      ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
          C₂ * Real.sqrt ((D₁ * t ^ (-(n : ℝ) / 2)) ^ 2 + (D₀ * t ^ (-(n : ℝ) / 2)) ^ 2 +
            (‖P₁‖ * t ^ (1 - (n : ℝ) / 2)) ^ 2 + (‖P₁‖ * Real.exp (-α * t)) ^ 2) := hsqrt
      _ ≤ C₂ * S_sum := mul_le_mul_of_nonneg_left hrad (Real.sqrt_nonneg _)

/-- Subcritical (`0 < μ < 2`, `n ≥ 1`) optimal two-sided `L²` decay/growth bounds: with initial
data `u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and `u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, the mild solution satisfies
`C₁ ‖P₁‖ t^{1 - n/2} ≤ ‖u(t, ·)‖_{L²} ≤`
`C₂ (‖u₁‖_{1,1} t^{-n/2} + ‖u₀‖₁ t^{-n/2} + ‖P₁‖ t^{1 - n/2} + ‖P₁‖ exp(-α t))`
for sufficiently large `t`. -/
theorem theorem_1_2_subcritical_optimal {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ α > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁ * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
              C₂ * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) * t ^ (-(n : ℝ) / 2) +
                (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2) +
                ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * Real.exp (-α * t)) := by
  obtain ⟨C_err, hC_err, t_err, ht_err, _, herr⟩ :=
    integral_norm_sq_sub_chiProfile_le hn hμ0 hμ2
  exact osc_profile_optimal_decay hn μ (chiProfile μ)
    ⟨C_err, hC_err, t_err, ht_err, herr⟩
    (lemma51_chiProfile_lowFreq hn hμ0 hμ2)
    (chiProfile_highFreq_decay hn hμ0 hμ2 one_pos)

/-! ### Section 6 (`μ = 2`): Critical Profile Bounds and **Theorem 1.6** -/

/-- High-frequency exponential decay for the critical profile `nuCritProfile` on `{ξ | η ≤ ‖ξ‖}`
(`η > 0`). -/
theorem nuCritProfile_highFreq_decay {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖nuCritProfile t P₁ ξ‖ ^ 2)
        {ξ | η ≤ ‖ξ‖} ∧
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | η ≤ ‖ξ‖}, ‖nuCritProfile t P₁ ξ‖ ^ 2 ≤
        C * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by
  let q := Real.log (1 + η) / η
  have hq_pos : 0 < q := div_pos (Real.log_pos (by linarith)) hη
  have hq_lt1 : q < 1 := (div_lt_one hη).mpr (log_one_add_lt_self hη)
  have h1q : 0 < 1 - q ^ 2 := by nlinarith
  let K : ℝ := (1 / (η * Real.sqrt (1 - q ^ 2))) ^ 2
  refine profile_highFreq_decay_of_bound (K := K) hn zero_lt_two hη (by positivity)
    nuCritProfile (fun t P₁ ↦ (measurable_nuCritProfile t P₁).aestronglyMeasurable.norm.pow 2)
    fun t P₁ ξ hξ ↦ ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_nuCritProfile_highFreq_le hη t P₁ hξ) 2
  have hpow : ((1 + ‖ξ‖) ^ (-t)) ^ 2 = (1 + ‖ξ‖) ^ (-2 * t) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
  exact hsq.trans_eq (by rw [mul_pow, mul_pow, hpow]; dsimp only [K, q]; ring)

/-- Two-sided `t^{2 - n}` asymptotic estimates for the critical-damping low-frequency profile
integral `∫_{‖ξ‖ ≤ R} ‖nuCritProfile t P₁ ξ‖² dξ` on any ball of radius `R > 0` (`n ≥ 1`). -/
theorem nuCritProfile_ball_bounds {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖nuCritProfile t P₁ ξ‖ ^ 2)
        (Metric.closedBall 0 R) ∧
      C₁ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) ≤
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖nuCritProfile t P₁ ξ‖ ^ 2 ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖nuCritProfile t P₁ ξ‖ ^ 2 ≤
        C₂ * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨η, hη, hcrit⟩ := two_sub_log_sq_equiv
  obtain ⟨C_low, hC_low, _, _, _, _, _, _, hlow_rad, _⟩ :=
    radial_one_add_rpow_ball_and_ext hn zero_lt_two hR (by norm_num : (-1 : ℝ) < 0)
  let t₀ := max (max (1 / η) (1 / R)) 2
  have ht₀ : 0 < t₀ := by positivity
  have hS : 0 < surfaceArea n := surfaceArea_pos hn
  let C₁ : ℝ := surfaceArea n / n * (Real.exp (-2) / 4)
  refine ⟨C₁, by positivity, C_low, hC_low, t₀, ht₀, fun t ht P₁ ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_right _ 2).trans ht
  have htpos : 0 < t := by linarith
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖nuCritProfile t P₁ ξ‖ ^ 2) volume :=
    (measurable_nuCritProfile t P₁).aestronglyMeasurable.norm.pow 2
  obtain ⟨hint_rad, hle_rad⟩ := hlow_rad t htpos
  have hpt_up : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) R) : Measure E),
      ‖nuCritProfile t P₁ ξ‖ ^ 2 ≤ t ^ 2 * ‖P₁‖ ^ 2 * ((1 + ‖ξ‖) ^ (-2 * t) * ‖ξ‖ ^ (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean n hn)] with ξ hne0
    have hrpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
    have hf_pos : 0 < ‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2 := two_sub_log_sq_pos hrpos
    have hsf_pos : 0 < Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := Real.sqrt_pos.mpr hf_pos
    have hfac : 1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) *
          Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) =
        t * (Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) /
          (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))) := by field_simp
    have hval_le : |(1 + ‖ξ‖) ^ (-t) * (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
          Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))| ≤
        t * (1 + ‖ξ‖) ^ (-t) := by
      rw [mul_assoc ((1 + ‖ξ‖) ^ (-t)), hfac, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg htpos.le]
      calc
        (1 + ‖ξ‖) ^ (-t) * (t * |Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) /
            (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))|) ≤
            (1 + ‖ξ‖) ^ (-t) * (t * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sin_div_le_one _) htpos.le)
            (Real.rpow_nonneg (by positivity) _)
        _ = t * (1 + ‖ξ‖) ^ (-t) := by ring
    rw [nuCritProfile_eq_of_pos t P₁ hrpos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right hval_le (norm_nonneg P₁)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have hpow : ((1 + ‖ξ‖) ^ (-t)) ^ 2 = (1 + ‖ξ‖) ^ (-2 * t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, hpow]
    simp only [Real.rpow_zero, mul_one]; ring
  obtain ⟨hint_ball, hup_ball⟩ := integrableOn_and_setIntegral_le_mul hmeas (fun _ ↦ sq_nonneg _)
    (by positivity : 0 ≤ t ^ 2 * ‖P₁‖ ^ 2) hpt_up hint_rad hle_rad
  refine ⟨hint_ball, ?_, ?_⟩
  · let r₀ : ℝ := 1 / (1 * t)
    have hr₀_η : r₀ ≤ η := by
      dsimp only [r₀]; rw [one_mul, div_le_iff₀ htpos]
      have h1 := mul_le_mul_of_nonneg_left (((le_max_left (1 / η) (1 / R)).trans
        (le_max_left _ 2)).trans ht) hη.1.le
      rwa [mul_one_div_cancel hη.1.ne'] at h1
    have hr₀_R : r₀ ≤ R := by
      dsimp only [r₀]; rw [one_mul, div_le_iff₀ htpos]
      have h1 := mul_le_mul_of_nonneg_left (((le_max_right (1 / η) (1 / R)).trans
        (le_max_left _ 2)).trans ht) hR.le
      rwa [mul_one_div_cancel hR.ne'] at h1
    have hpt_low : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) r₀) : Measure E),
        t ^ 2 * (Real.exp (-2) / 4) * ‖P₁‖ ^ 2 ≤ ‖nuCritProfile t P₁ ξ‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_euclidean n hn),
        ae_restrict_mem measurableSet_closedBall] with ξ hne0 hξr₀
      rw [mem_closedBall_zero_iff] at hξr₀
      have hrpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
      have hf_pos : 0 < ‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2 := two_sub_log_sq_pos hrpos
      have hsf_pos : 0 < Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := Real.sqrt_pos.mpr hf_pos
      have hx_pos : 0 < t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) := mul_pos htpos hsf_pos
      have hf_le : ‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2 ≤ 2 * ‖ξ‖ ^ 3 :=
        (hcrit ‖ξ‖ ⟨hrpos.le, hξr₀.trans hr₀_η⟩).2
      have hx_sq_le : (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hf_pos.le]
        have h1 : ‖ξ‖ ^ 3 ≤ r₀ ^ 3 := pow_le_pow_left₀ hrpos.le hξr₀ 3
        have h2 : t ^ 2 * (2 * r₀ ^ 3) = 2 / t := by dsimp only [r₀]; field_simp
        have h3 : 2 / t ≤ 1 := (div_le_one htpos).mpr ht2
        calc
          t ^ 2 * (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) ≤ t ^ 2 * (2 * ‖ξ‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hf_le (sq_nonneg t)
          _ ≤ t ^ 2 * (2 * r₀ ^ 3) := by gcongr
          _ = 2 / t := h2
          _ ≤ 1 := h3
      have hx_le : t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) ≤ 1 := by
        nlinarith [sq_nonneg (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) - 1)]
      have hsin_ge : 1 / 2 ≤ Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) /
          (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) :=
        half_le_sin_div_of_Ioc hx_pos hx_le
      have hexp_ge : Real.exp (-1) ≤ (1 + ‖ξ‖) ^ (-t) := by
        rw [Real.rpow_def_of_pos (by linarith [hrpos]), Real.exp_le_exp]
        have hlog := log_one_add_le_self hrpos.le
        have htr : t * ‖ξ‖ ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hξr₀ htpos.le
          dsimp only [r₀] at h1
          rwa [one_mul, mul_one_div_cancel htpos.ne'] at h1
        have hmul : Real.log (1 + ‖ξ‖) * t ≤ 1 :=
          (mul_le_mul_of_nonneg_right hlog htpos.le).trans (by linarith)
        linarith
      have hfac : 1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2) *
            Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) =
          t * (Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) /
            (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))) := by field_simp
      rw [nuCritProfile_eq_of_pos t P₁ hrpos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpos_sin : 0 ≤ Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) /
          (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) := by linarith
      have hval_ge : t * (Real.exp (-1) / 2) ≤
          |(1 + ‖ξ‖) ^ (-t) * (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
            Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))| := by
        rw [mul_assoc ((1 + ‖ξ‖) ^ (-t)), hfac, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg htpos.le,
          abs_of_nonneg hpos_sin]
        calc
          t * (Real.exp (-1) / 2) = Real.exp (-1) * (t * (1 / 2)) := by ring
          _ ≤ (1 + ‖ξ‖) ^ (-t) * (t * (Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 -
                (Real.log (1 + ‖ξ‖)) ^ 2)) /
              (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)))) :=
            mul_le_mul hexp_ge (mul_le_mul_of_nonneg_left hsin_ge htpos.le) (by positivity)
              (Real.rpow_nonneg (by positivity) _)
      have hnorm_ge : t * (Real.exp (-1) / 2) * ‖P₁‖ ≤
          |(1 + ‖ξ‖) ^ (-t) * (1 / Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2)) *
            Real.sin (t * Real.sqrt (‖ξ‖ ^ 2 - (Real.log (1 + ‖ξ‖)) ^ 2))| * ‖P₁‖ :=
        mul_le_mul_of_nonneg_right hval_ge (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hexp2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
        rw [sq, ← Real.exp_add]; norm_num
      refine hsq.trans_eq' ?_
      rw [mul_pow, mul_pow, div_pow, hexp2]; ring
    simpa [C₁] using closedBall_rpow_lower_of_ae hn one_pos htpos hr₀_R P₁ hint_ball hpt_low
  · have heq : t ^ 2 * ‖P₁‖ ^ 2 * (C_low * t ^ (-(0 + (n : ℝ)))) =
        C_low * ‖P₁‖ ^ 2 * t ^ (2 - (n : ℝ)) := by
      rw [zero_add, ← rpow_two_sub_nat_eq htpos n, Real.rpow_two]; ring
    exact hup_ball.trans_eq heq

/-- Critical-damping (`μ = 2`, `n ≥ 1`) optimal two-sided `L²` decay/growth bounds: with initial
data `u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and `u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, the mild solution satisfies
`C₁ ‖P₁‖ t^{1 - n/2} ≤ ‖u(t, ·)‖_{L²} ≤
C₂ (‖u₁‖_{1,1} t^{-n/2} + ‖u₀‖₁ t^{-n/2} + ‖P₁‖ t^{1 - n/2} + ‖P₁‖ exp(-α t))`
for sufficiently large `t`. -/
theorem theorem_1_6_critical_optimal {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ α > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁ * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n 2 u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n 2 u₀ u₁ t)‖ ≤
              C₂ * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) * t ^ (-(n : ℝ) / 2) +
                (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2) +
                ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * Real.exp (-α * t)) := by
  obtain ⟨C_err, hC_err, t_err, ht_err, _, herr⟩ := integral_norm_sq_sub_nuCritProfile_le hn
  exact osc_profile_optimal_decay hn 2 nuCritProfile
    ⟨C_err, hC_err, t_err, ht_err, herr⟩
    (nuCritProfile_ball_bounds hn one_pos)
    (nuCritProfile_highFreq_decay hn one_pos)

/-! ### Unified Optimal Rates and Dimension Classification (`n = 1` and `n = 2`) -/

private lemma osc_upper_to_optimal_rpow {n : ℕ} {μ C₁ C₂ α : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hα : 0 < α)
    (hsub : ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁ * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
              C₂ * (weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) * t ^ (-(n : ℝ) / 2) +
                (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * t ^ (-(n : ℝ) / 2) +
                ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * Real.exp (-α * t))) :
    ∃ C₁' > 0, ∃ C₂' > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁' * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
              C₂' * (‖h1ToLp n u₀‖ + (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
                ‖u₁‖ + weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)) *
                  t ^ (1 - (n : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨K_exp, hK_exp, hexp⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := (n : ℝ) / 2 - 1) hα
  refine ⟨C₁, hC₁, C₂ * (2 + K_exp), by positivity, fun u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  obtain ⟨t₁, ht₁, hbd⟩ := hsub u₀ u₁ hu₀ hu₁
  refine ⟨max t₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hbd t ((le_max_left t₁ 1).trans ht)
  refine ⟨hlow, hup.trans ?_⟩
  have ht1 : 1 ≤ t := (le_max_right t₁ 1).trans ht
  have h1 : t ^ (-(n : ℝ) / 2) ≤ t ^ (1 - (n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have h2 : Real.exp (-α * t) ≤ K_exp * t ^ (1 - (n : ℝ) / 2) := by
    simpa [neg_sub] using hexp t ht1
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  set P₁ := dataMass (u₁ : E → ℂ)
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hD₁ : 0 ≤ D₁ := weightedL1Norm_nonneg _
  have hP₁ : ‖P₁‖ ≤ D₁ := norm_dataMass_le_weightedL1 hu₁
  have hsum : D₁ + D₀ + ‖P₁‖ + K_exp * ‖P₁‖ ≤
      (2 + K_exp) * (‖h1ToLp n u₀‖ + D₀ + ‖u₁‖ + D₁) := by
    have hnn1 : 0 ≤ (2 + K_exp) * (‖h1ToLp n u₀‖ + ‖u₁‖) := by positivity
    have hnn2 : 0 ≤ (1 + K_exp) * D₀ := by positivity
    nlinarith [hK_exp, hP₁, hD₀, hD₁]
  have htpow_nn : 0 ≤ t ^ (1 - (n : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  calc
    C₂ * (D₁ * t ^ (-(n : ℝ) / 2) + D₀ * t ^ (-(n : ℝ) / 2) +
        ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * Real.exp (-α * t)) ≤
        C₂ * (D₁ * t ^ (1 - (n : ℝ) / 2) + D₀ * t ^ (1 - (n : ℝ) / 2) +
          ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) + ‖P₁‖ * (K_exp * t ^ (1 - (n : ℝ) / 2))) := by
      gcongr
    _ = C₂ * (D₁ + D₀ + ‖P₁‖ + K_exp * ‖P₁‖) * t ^ (1 - (n : ℝ) / 2) := by ring
    _ ≤ C₂ * ((2 + K_exp) * (‖h1ToLp n u₀‖ + D₀ + ‖u₁‖ + D₁)) * t ^ (1 - (n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC₂.le) htpow_nn
    _ = C₂ * (2 + K_exp) * (‖h1ToLp n u₀‖ + D₀ + ‖u₁‖ + D₁) * t ^ (1 - (n : ℝ) / 2) := by
      ring

/-- Unified two-sided optimal `L²` rate `t ^ (1 - n / 2)` for all damping parameters `μ > 0`. -/
theorem optimal_decay_all_mu {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        ∃ t₀ > 0, ∀ t ≥ t₀,
          let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
          C₁ * ‖P₁‖ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ∧
            ‖h1ToLp n (waveSol n μ u₀ u₁ t)‖ ≤
              C₂ * (‖h1ToLp n u₀‖ + (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
                ‖u₁‖ + weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)) *
                  t ^ (1 - (n : ℝ) / 2) := by
  rcases lt_trichotomy μ 2 with hμ2 | rfl | hμ2
  · obtain ⟨C₁, hC₁, C₂, hC₂, α, hα, hsub⟩ := theorem_1_2_subcritical_optimal hn hμ hμ2
    exact osc_upper_to_optimal_rpow hC₁ hC₂ hα hsub
  · obtain ⟨C₁, hC₁, C₂, hC₂, α, hα, hcrit⟩ := theorem_1_6_critical_optimal hn
    exact osc_upper_to_optimal_rpow hC₁ hC₂ hα hcrit
  · exact theorem_1_4_supercritical_optimal hn hμ2

/-- Dimension `n = 1` blowup classification: for every `μ > 0` and initial data with nonzero
mass `dataMass u₁ ≠ 0`, `‖u(t, ·)‖_{L²}` grows at the exact rate `√t` and tends to `+∞` as
`t → ∞`. -/
theorem norm_waveSol_dim1_blowup {μ : ℝ} (hμ : 0 < μ)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin 1)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (hu₀ : Integrable (h1ToLp 1 u₀ : EuclideanSpace ℝ (Fin 1) → ℂ) volume)
    (hu₁ : Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin 1) → ℂ) x‖) volume)
    (hP₁ : dataMass (u₁ : EuclideanSpace ℝ (Fin 1) → ℂ) ≠ 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      c₁ * Real.sqrt t ≤ ‖h1ToLp 1 (waveSol 1 μ u₀ u₁ t)‖ ∧
        ‖h1ToLp 1 (waveSol 1 μ u₀ u₁ t)‖ ≤ c₂ * Real.sqrt t ∧
        Tendsto (fun t ↦ ‖h1ToLp 1 (waveSol 1 μ u₀ u₁ t)‖) atTop atTop := by
  obtain ⟨C₁, hC₁, C₂, _, hopt⟩ := optimal_decay_all_mu (n := 1) le_rfl hμ
  obtain ⟨t₀, ht₀, hbd⟩ := hopt u₀ u₁ hu₀ hu₁
  set P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin 1) → ℂ)
  set N_sum := ‖h1ToLp 1 u₀‖ + (∫ x, ‖(h1ToLp 1 u₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x‖) +
    ‖u₁‖ + weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin 1) → ℂ)
  have hc₁ : 0 < C₁ * ‖P₁‖ := mul_pos hC₁ (norm_pos_iff.mpr hP₁)
  let c₂ : ℝ := max (C₂ * N_sum) 1
  have hsqrt_t : ∀ t : ℝ, t ^ (1 - ((1 : ℕ) : ℝ) / 2) = Real.sqrt t := fun t ↦ by
    rw [Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have htend : Tendsto (fun t ↦ ‖h1ToLp 1 (waveSol 1 μ u₀ u₁ t)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_sqrt_atTop).const_mul_atTop hc₁)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have h1 := (hbd t ht).1
    rwa [hsqrt_t t] at h1
  refine ⟨C₁ * ‖P₁‖, hc₁, c₂, lt_of_lt_of_le zero_lt_one (le_max_right _ _), t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hbd t ht
  rw [hsqrt_t t] at hlow hup
  exact ⟨hlow, hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), htend⟩

/-- Dimension `n = 2` non-decay and non-blowup classification: for every `μ > 0` and initial
data with nonzero mass `dataMass u₁ ≠ 0`, `‖u(t, ·)‖_{L²}` remains bounded above and bounded
away from `0` by positive constants as `t → ∞`. -/
theorem norm_waveSol_dim2_bounded_away {μ : ℝ} (hμ : 0 < μ)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin 2)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hu₀ : Integrable (h1ToLp 2 u₀ : EuclideanSpace ℝ (Fin 2) → ℂ) volume)
    (hu₁ : Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin 2) → ℂ) x‖) volume)
    (hP₁ : dataMass (u₁ : EuclideanSpace ℝ (Fin 2) → ℂ) ≠ 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      c₁ ≤ ‖h1ToLp 2 (waveSol 2 μ u₀ u₁ t)‖ ∧ ‖h1ToLp 2 (waveSol 2 μ u₀ u₁ t)‖ ≤ c₂ := by
  obtain ⟨C₁, hC₁, C₂, _, hopt⟩ := optimal_decay_all_mu (n := 2) (by norm_num) hμ
  obtain ⟨t₀, ht₀, hbd⟩ := hopt u₀ u₁ hu₀ hu₁
  set P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin 2) → ℂ)
  set N_sum := ‖h1ToLp 2 u₀‖ + (∫ x, ‖(h1ToLp 2 u₀ : EuclideanSpace ℝ (Fin 2) → ℂ) x‖) +
    ‖u₁‖ + weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin 2) → ℂ)
  let c₂ : ℝ := max (C₂ * N_sum) 1
  refine ⟨C₁ * ‖P₁‖, mul_pos hC₁ (norm_pos_iff.mpr hP₁), c₂,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hbd t ht
  have hexp0 : t ^ (1 - ((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  rw [hexp0, mul_one] at hlow hup
  exact ⟨hlow, hup.trans (le_max_left _ _)⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness (Schwartz Gaussian Data) -/

private def gaussianSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 : ℂ)) (by simp)

/-- Schwartz Gaussian initial displacement `u₀(x) = exp(-‖x‖²)` in `H¹(ℝⁿ)`. -/
def gaussianInitH1 (n : ℕ) : H^{1}(EuclideanSpace ℝ (Fin n)) :=
  SchwartzMap.toBesselPotentialSpaceCLM 1 2 (gaussianSchwartz n)

/-- Schwartz Gaussian initial velocity `u₁(x) = exp(-‖x‖²)` in `L²(ℝⁿ)`. -/
def gaussianInitL2 (n : ℕ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (gaussianSchwartz n).toLp 2

/-- The `L²` embedding of `gaussianInitH1 n` coincides with `gaussianInitL2 n`. -/
theorem gaussianInit_h1ToLp_eq (n : ℕ) : h1ToLp n (gaussianInitH1 n) = gaussianInitL2 n := by
  rw [gaussianInitH1, gaussianInitL2, h1ToLp_def, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    BesselPotentialSpace.toLpₗᵢ_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

/-- `h1ToLp n (gaussianInitH1 n)` belongs to `L¹(ℝⁿ)`. -/
theorem integrable_h1ToLp_gaussianInit (n : ℕ) :
    Integrable (h1ToLp n (gaussianInitH1 n) : EuclideanSpace ℝ (Fin n) → ℂ) volume := by
  rw [gaussianInit_h1ToLp_eq, gaussianInitL2]
  exact (gaussianSchwartz n).integrable.congr
    (SchwartzMap.coeFn_toLp (gaussianSchwartz n) 2 volume).symm

/-- `gaussianInitL2 n` belongs to the weighted space `L^{1,1}(ℝⁿ)`. -/
theorem integrable_weightedL1_gaussianInit (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) * ‖(gaussianInitL2 n : EuclideanSpace ℝ (Fin n) → ℂ) x‖)
      volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ := gaussianSchwartz n
  have h0 : Integrable (fun x : E ↦ ‖φ x‖) volume := φ.integrable.norm
  have h1 : Integrable (fun x : E ↦ ‖x‖ * ‖φ x‖) volume := by
    simpa only [pow_one] using φ.integrable_pow_mul volume 1
  have hsum : Integrable (fun x : E ↦ (1 + ‖x‖) * ‖φ x‖) volume :=
    (h0.add h1).congr (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
  refine hsum.congr ?_
  filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume] with x hx
  change (1 + ‖x‖) * ‖φ x‖ = (1 + ‖x‖) * ‖((φ.toLp 2 volume : E → ℂ) x)‖
  rw [hx]

/-- `dataMass (gaussianInitL2 n)` is strictly positive on the real axis and hence nonzero. -/
theorem dataMass_gaussianInit_ne_zero (n : ℕ) :
    dataMass (gaussianInitL2 n : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ := gaussianSchwartz n
  have hint_r : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    refine φ.integrable.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show φ x = ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) by simp [φ, gaussianSchwartz],
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos_r : 0 < ∫ x : E, Real.exp (-‖x‖ ^ 2) := integral_exp_pos hint_r
  have hmass_eq : dataMass (gaussianInitL2 n : E → ℂ) =
      ((∫ x : E, Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [dataMass_def]
    refine (integral_congr_ae ?_).trans integral_ofReal
    filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume] with x hx
    change (φ.toLp 2 volume : E → ℂ) x = ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)
    rw [hx]
    simp [φ, gaussianSchwartz]
  rw [hmass_eq]
  exact Complex.ofReal_ne_zero.mpr hpos_r.ne'

/-- Joint intended-domain non-vacuity check: for every `n ≥ 1` and `μ > 0`, the genuine Schwartz
Gaussian pair `(gaussianInitH1 n, gaussianInitL2 n)` satisfies every hypothesis of the asymptotic
profile and optimal-decay theorems with `dataMass ≠ 0` and exhibits the exact `t^{1 - n / 2}` rate.
-/
theorem gaussianInit_joint_nonvacuity {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (h1ToLp n (gaussianInitH1 n) : EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable (fun x ↦ (1 + ‖x‖) * ‖(gaussianInitL2 n : EuclideanSpace ℝ (Fin n) → ℂ) x‖)
        volume ∧
      dataMass (gaussianInitL2 n : EuclideanSpace ℝ (Fin n) → ℂ) ≠ 0 ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
        c₁ * t ^ (1 - (n : ℝ) / 2) ≤ ‖h1ToLp n (waveSol n μ (gaussianInitH1 n)
            (gaussianInitL2 n) t)‖ ∧
          ‖h1ToLp n (waveSol n μ (gaussianInitH1 n) (gaussianInitL2 n) t)‖ ≤
            c₂ * t ^ (1 - (n : ℝ) / 2) := by
  have hu₀ := integrable_h1ToLp_gaussianInit n
  have hu₁ := integrable_weightedL1_gaussianInit n
  have hP₁ := dataMass_gaussianInit_ne_zero n
  obtain ⟨C₁, hC₁, C₂, _, hopt⟩ := optimal_decay_all_mu hn hμ
  obtain ⟨t₀, ht₀, hbd⟩ := hopt (gaussianInitH1 n) (gaussianInitL2 n) hu₀ hu₁
  set P₁ := dataMass (gaussianInitL2 n : EuclideanSpace ℝ (Fin n) → ℂ)
  set N_sum := ‖h1ToLp n (gaussianInitH1 n)‖ +
    (∫ x, ‖(h1ToLp n (gaussianInitH1 n) : EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
    ‖gaussianInitL2 n‖ + weightedL1Norm (gaussianInitL2 n : EuclideanSpace ℝ (Fin n) → ℂ)
  let c₂ : ℝ := max (C₂ * N_sum) 1
  refine ⟨hu₀, hu₁, hP₁, C₁ * ‖P₁‖, mul_pos hC₁ (norm_pos_iff.mpr hP₁), c₂,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hbd t ht
  exact ⟨hlow, hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (ht₀.le.trans ht) _))⟩

end Papers.arxiv_2209_10154

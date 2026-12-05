module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12554.BackgroundAndEstimates
public import Papers.arxiv_2206_12554.DeterministicConvergence
public import Papers.arxiv_2206_12554.SubgaussianSpectrum

/-!
# Subgaussian Convergence of QuantileABK

High-probability dimension-independent convergence guarantees for `QuantileABK` on subgaussian-type
random linear systems (`\label{thm:subgcase}`, Theorem 1.10, and `\label{thm:informalsubgcase}`,
Theorem 1.1) and the concrete dimension-independent numerical rate check (`arxiv_new.tex:568`)
under standard Lean axioms (`arXiv:2206.12554`).

## Main declarations

* **Subgaussian QuantileABK (Theorems 1.10 & 1.1)**: `subgaussianC3`, `subgaussianEps`,
  `subgaussianEps_sq`, `subgaussianEps_nonneg`, `subgaussianEps_lt_one_iff`,
  `subgaussianStepCoeff`, `subgaussianOptAlpha`, `subgaussianABKExactRate`, `subgaussianABKRate`,
  `quantileABK_subgaussian_of_spectral_bounds`, `quantileABK_subgaussian_convergence`,
  `quantileABK_subgaussian_exact_ceil_convergence`, `quantileABK_informal_subgaussian_convergence`.
* **Concrete numerical example (`arxiv_new.tex:568`)**: `one_sub_rate_pow_80_lt_one_tenth`,
  `one_hundredth_lt_one_sub_rate_pow_80`.

## Source correspondence

`arxiv_new.tex` (`arXiv:2206.12554`): `\label{thm:subgcase}`
(Theorem 1.10), `\label{eq:betacondition}`, `\label{eq:subgalpha}`, `\label{thm:informalsubgcase}`
(Theorem 1.1), `\label{sec:proof_subgaus}`, and the concrete numerical check at line `568`.

## Formalization notes

1. `\label{eq:betacondition}` (`arxiv_new.tex:551`) prints `ε = β / (C_3 (1 - q + β)(q - β)^6)`
   with sign typo `1 - q + β` and a missing square root, and `C_q, c_q, c_{ε,q,β}` also depend
   on `(β, K, D)` (disproof in `SubgaussianQuantileRK.not_printed_subgaussianEps_cor_subst`).
2. Line `568` says `(1 - 0.0287)^80` reduces initial distance by `10×` in `80` iterations; this
   holds for squared Euclidean error (`(1 - 0.0287)^80 < 1/10`), whereas the square root exceeds
   `1/10` (`(1/10)^2 < (1 - 0.0287)^80`).
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator ProbabilityTheory

/-! ### 1. Subgaussian Parameters and Theorem 1.10 (`\label{thm:subgcase}`) -/

section SubgaussianABK

/-- Explicit constant `C_3(K, D) = ((1 + C K^2)(24 D)^2)^{-2}` in `\label{eq:betacondition}`. -/
noncomputable def subgaussianC3 (K D : ℝ) : ℝ :=
  1 / ((1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4)

theorem subgaussianC3_def (K D : ℝ) :
    subgaussianC3 K D = 1 / ((1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4) := by rfl

/-- Repaired parameter `ε(β, q, K, D)` matching `Cor 1.9` under `Prop 3.5` and `Thm 3.7`. -/
noncomputable def subgaussianEps (β q K D : ℝ) : ℝ :=
  (1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2 *
    (Real.sqrt β / (Real.sqrt (1 - q - β) * (q - β) ^ 3))

theorem subgaussianEps_def (β q K D : ℝ) :
    subgaussianEps β q K D = (1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2 *
      (Real.sqrt β / (Real.sqrt (1 - q - β) * (q - β) ^ 3)) := by rfl

/-- Exact square identity `ε^2 = β / (C_3 (1 - q - β) (q - β)^6)` (`\label{eq:betacondition}`). -/
theorem subgaussianEps_sq {β q K D : ℝ} (hβ0 : 0 ≤ β) (hqβ : q < 1 - β) :
    subgaussianEps β q K D ^ 2 =
      β / (subgaussianC3 K D * (1 - q - β) * (q - β) ^ 6) := by
  have h1qβ : 0 < 1 - q - β := by linarith
  have hsq1 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0
  have hsq2 : Real.sqrt (1 - q - β) ^ 2 = 1 - q - β := Real.sq_sqrt h1qβ.le
  have hD4 : ((24 * D) ^ 2) ^ 2 = (24 * D) ^ 4 := by ring
  have hqb6 : ((q - β) ^ 3) ^ 2 = (q - β) ^ 6 := by ring
  rw [subgaussianEps_def, subgaussianC3_def, mul_pow, mul_pow, div_pow, mul_pow (Real.sqrt _),
    hsq1, hsq2, hD4, hqb6]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem subgaussianEps_nonneg {β q K D : ℝ} (hβq : β < q) (hD : 0 < D) :
    0 ≤ subgaussianEps β q K D := by
  have hqb : 0 < q - β := sub_pos.mpr hβq
  have hM : 0 ≤ 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
  rw [subgaussianEps_def]; positivity

theorem subgaussianEps_lt_one_iff {β q K D : ℝ} (hβ0 : 0 ≤ β) (hβq : β < q) (hqβ : q < 1 - β)
    (hD : 0 < D) :
    subgaussianEps β q K D < 1 ↔
      β / (subgaussianC3 K D * (1 - q - β) * (q - β) ^ 6) < 1 := by
  have hnn : 0 ≤ subgaussianEps β q K D := subgaussianEps_nonneg hβq hD
  rw [← subgaussianEps_sq hβ0 hqβ]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ (sq_lt_one_iff₀ hnn).mp h⟩

/-- Dimension-independent step-size multiplier `c_{ε, q, β, K, D}` in `\label{eq:subgalpha}`. -/
noncomputable def subgaussianStepCoeff (ε β q K D : ℝ) : ℝ :=
  q * (1 - ε) /
    ((1 + subgaussianOpNormC * K ^ 2) - ε * (2 - ε) * ((q - β) ^ 3 / (24 * D) ^ 2))

theorem subgaussianStepCoeff_def (ε β q K D : ℝ) :
    subgaussianStepCoeff ε β q K D = q * (1 - ε) /
      ((1 + subgaussianOpNormC * K ^ 2) - ε * (2 - ε) * ((q - β) ^ 3 / (24 * D) ^ 2)) := by
  rfl

/-- Deterministic `O(n)` step size `α = c_{ε, q, β, K, D} * n` in `\label{eq:subgalpha}`. -/
noncomputable def subgaussianOptAlpha (ε β q K D : ℝ) (n : ℕ) : ℝ :=
  subgaussianStepCoeff ε β q K D * (n : ℝ)

theorem subgaussianOptAlpha_def (ε β q K D : ℝ) (n : ℕ) :
    subgaussianOptAlpha ε β q K D n = subgaussianStepCoeff ε β q K D * (n : ℝ) := by rfl

/-- Exact contraction decrement when `q * m ∈ ℕ` (`arxiv_new.tex:836`). -/
noncomputable def subgaussianABKExactRate (ε β q K D : ℝ) : ℝ :=
  (1 - ε) ^ 2 * (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2)

theorem subgaussianABKExactRate_def (ε β q K D : ℝ) :
    subgaussianABKExactRate ε β q K D =
      (1 - ε) ^ 2 * (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) := by rfl

/-- General contraction decrement valid for all real `q ∈ (β, 1 - β)` (`arxiv_new.tex:563`). -/
noncomputable def subgaussianABKRate (ε β q K D : ℝ) : ℝ :=
  (1 / 2 : ℝ) * subgaussianABKExactRate ε β q K D

theorem subgaussianABKRate_def (ε β q K D : ℝ) :
    subgaussianABKRate ε β q K D = (1 / 2 : ℝ) * subgaussianABKExactRate ε β q K D := by rfl

private lemma spectral_envelope_s0_le_M0 {β q K D : ℝ} (hβ0 : 0 ≤ β) (hβq : β < q) (hqβ : q < 1 - β)
    (hK : 1 ≤ K) (hD : (1 / 6 : ℝ) ≤ D) :
    let s₀ := (q - β) ^ 3 / (24 * D) ^ 2
    let M₀ := 1 + subgaussianOpNormC * K ^ 2
    0 < s₀ ∧ 2 * s₀ ≤ M₀ ∧ M₀ < 434 * K ^ 2 + 1 := by
  have hqb : 0 < q - β := sub_pos.mpr hβq
  have hqb1 : q - β ≤ 1 := by linarith
  have h4D : 4 ≤ 24 * D := by linarith
  have hD2 : (16 : ℝ) ≤ (24 * D) ^ 2 := by nlinarith
  have hs0_pos : 0 < (q - β) ^ 3 / (24 * D) ^ 2 := div_pos (pow_pos hqb 3) (by positivity)
  have hs0_le : (q - β) ^ 3 / (24 * D) ^ 2 ≤ 1 / 16 :=
    (div_le_div_of_nonneg_left (pow_nonneg hqb.le 3) (by norm_num) hD2).trans
      (div_le_div_of_nonneg_right (pow_le_one₀ hqb.le hqb1) (by norm_num))
  have hM0_ge : (434 : ℝ) ≤ 1 + subgaussianOpNormC * K ^ 2 := by
    rw [subgaussianOpNormC_def]; nlinarith
  refine ⟨hs0_pos, by linarith, by rw [subgaussianOpNormC_def]; nlinarith [hK]⟩

private lemma subgaussian_eps_ratio_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {β q K D : ℝ}
    (hβq : β < q) (hK : 0 < K) (hD : 0 < D) :
    Real.sqrt β / Real.sqrt (1 - q - β) = subgaussianEps β q K D *
      (((q - β) ^ 3 / (24 * D) ^ 2 * ((m : ℝ) / (n : ℝ))) /
        ((1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqb_ne : (q - β) ^ 3 ≠ 0 := (pow_pos (sub_pos.mpr hβq) 3).ne'
  have hD_ne : (24 * D) ^ 2 ≠ 0 := (sq_pos_of_pos (by positivity)).ne'
  have hM_ne : 1 + subgaussianOpNormC * K ^ 2 ≠ 0 := by
    rw [subgaussianOpNormC_def]; positivity
  rw [subgaussianEps_def]
  field_simp [hm_pos.ne', hn_pos.ne', hqb_ne, hD_ne, hM_ne]

/-- Core deterministic spectral-to-rate bridge for subgaussian `QuantileABK` convergence. -/
theorem quantileABK_subgaussian_of_spectral_bounds {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [Nonempty n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q K D ε : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hK1 : 1 ≤ K) (hD6 : (1 / 6 : ℝ) ≤ D) (hε : ε ∈ Set.Ico 0 1)
    (hε_ge : subgaussianEps β q K D ≤ ε)
    (hm_gt : 288 * (Fintype.card n : ℝ) < (q - β) * (Fintype.card m : ℝ))
    (hs : ((q - β) ^ 3 / (24 * D) ^ 2) * ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) ≤
      restrictedMinSingularValueSq A (q - β))
    (hM : ‖A‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) *
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)))
    (hseq : IsQuantileABKSeq A b q (subgaussianOptAlpha ε β q K D (Fintype.card n)) x₀ x)
    (k : ℕ) :
    ‖x k - x_star‖ ^ 2 ≤ (1 - subgaussianABKRate ε β q K D) ^ k * ‖x₀ - x_star‖ ^ 2 ∧
      (0 ≤ 1 - subgaussianABKExactRate ε β q K D) ∧
      ((Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ) →
        ‖x k - x_star‖ ^ 2 ≤ (1 - subgaussianABKExactRate ε β q K D) ^ k * ‖x₀ - x_star‖ ^ 2) := by
  have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ
  have hq_pos : 0 < q := hβ0.trans_lt hq0
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hqm_gt : 288 < q * (Fintype.card m : ℝ) := by
    have h1 : (288 : ℝ) ≤ 288 * (Fintype.card n : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card n := by
        exact_mod_cast (Fintype.card_pos (α := n))
      linarith
    have h2 : (q - β) * (Fintype.card m : ℝ) ≤ q * (Fintype.card m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    linarith
  obtain ⟨hs0_pos, h2s0_le, _⟩ := spectral_envelope_s0_le_M0 hβ0 hq0 hqβ hK1 hD6
  set s₀ := (q - β) ^ 3 / (24 * D) ^ 2
  set M₀ := 1 + subgaussianOpNormC * K ^ 2
  have hM0_pos : 0 < M₀ := by linarith
  set ratio := (Fintype.card m : ℝ) / (Fintype.card n : ℝ)
  have hratio_pos : 0 < ratio := div_pos hm_pos hn_pos
  set s_lo := s₀ * ratio; set M_hi := M₀ * ratio
  have hs_lo_pos : 0 < s_lo := mul_pos hs0_pos hratio_pos
  have hM_hi_pos : 0 < M_hi := mul_pos hM0_pos hratio_pos
  have h2s_le : 2 * s_lo ≤ M_hi := by dsimp only [s_lo, M_hi]; nlinarith
  have hguard_1 := epsilon_step_guard_of_two_mul_le hs_lo_pos h2s_le hε
  set Den₀ := M₀ - ε * (2 - ε) * s₀
  have hDen₀_pos : 0 < Den₀ := by
    have hM0_sub : 0 ≤ M₀ - s₀ := by linarith only [h2s0_le, hs0_pos]
    have hsq_pos : 0 < (1 - ε) ^ 2 * s₀ := mul_pos (sq_pos_of_pos (sub_pos.mpr hε.2)) hs0_pos
    have hexpand : Den₀ = (M₀ - s₀) + (1 - ε) ^ 2 * s₀ := by dsimp only [Den₀]; ring
    linarith only [hM0_sub, hsq_pos, hexpand]
  have hDen₀_le : Den₀ ≤ M₀ := by
    dsimp only [Den₀]
    have hprod_nn : 0 ≤ ε * (2 - ε) * s₀ :=
      mul_nonneg (mul_nonneg hε.1 (by linarith only [hε.2])) hs0_pos.le
    linarith only [hprod_nn]
  set Den := M_hi - ε * (2 - ε) * s_lo
  have hDen_eq : Den = Den₀ * ratio := by dsimp only [Den, Den₀, M_hi, s_lo]; ring
  have hDen_pos : 0 < Den := hDen_eq ▸ mul_pos hDen₀_pos hratio_pos
  set ξ : ℝ := q * (Fintype.card m : ℝ) / (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ)
  have hceil_pos : (0 : ℝ) < Nat.ceil (q * (Fintype.card m : ℝ)) := by
    have := Nat.le_ceil (q * (Fintype.card m : ℝ)); linarith only [this, hqm_gt]
  have hξ_ge_half : (1 / 2 : ℝ) ≤ ξ := by
    dsimp only [ξ]
    rw [le_div_iff₀ hceil_pos]
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hq_pos.le hm_pos.le)
    linarith only [hlt, hqm_gt]
  have hξ_le_one : ξ ≤ 1 := (div_le_one hceil_pos).mpr (Nat.le_ceil _)
  have hξ_mem : ξ ∈ Set.Ioo 0 2 := ⟨by linarith only [hξ_ge_half], by linarith only [hξ_le_one]⟩
  have hξ_prod : (1 / 2 : ℝ) ≤ ξ * (2 - ξ) := by nlinarith only [hξ_ge_half, hξ_le_one]
  have hguard_ξ : (ξ * ((1 - ε) / Den)) * (M_hi + s_lo) ≤ 2 := by
    have hpos_fac : 0 ≤ ((1 - ε) / Den) * (M_hi + s_lo) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hε.2.le) hDen_pos.le)
        (add_nonneg hM_hi_pos.le hs_lo_pos.le)
    calc (ξ * ((1 - ε) / Den)) * (M_hi + s_lo)
        = ξ * (((1 - ε) / Den) * (M_hi + s_lo)) := by ring
      _ ≤ 1 * (((1 - ε) / Den) * (M_hi + s_lo)) := mul_le_mul_of_nonneg_right hξ_le_one hpos_fac
      _ ≤ 2 := by simpa only [one_mul] using hguard_1
  have hα_eq : subgaussianOptAlpha ε β q K D (Fintype.card n) =
      ξ * (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) * ((1 - ε) / Den) := by
    rw [subgaussianOptAlpha_def, subgaussianStepCoeff_def]
    dsimp only [ξ, Den, Den₀, M_hi, s_lo, M₀, s₀, ratio]
    field_simp [hceil_pos.ne', hDen₀_pos.ne', hm_pos.ne', hn_pos.ne']
  have hε_le : Real.sqrt β / Real.sqrt (1 - q - β) ≤ ε * (s_lo / M_hi) := by
    have h_eq : Real.sqrt β / Real.sqrt (1 - q - β) = subgaussianEps β q K D * (s_lo / M_hi) := by
      dsimp only [s_lo, M_hi, s₀, M₀, ratio]
      have hqm_ne : (q - β) ^ 3 ≠ 0 := (pow_pos (sub_pos.mpr hq0) 3).ne'
      have hD_ne : (24 * D) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith only [hD6] : 0 < 24 * D)).ne'
      have hM_ne : 1 + subgaussianOpNormC * K ^ 2 ≠ 0 := hM0_pos.ne'
      rw [subgaussianEps_def]
      field_simp [hm_pos.ne', hn_pos.ne', hqm_ne, hD_ne, hM_ne]
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right hε_ge (div_nonneg hs_lo_pos.le hM_hi_pos.le)
  have hconv := quantileABK_epsilon_convergence_of_spectral_bounds A b x_star x₀ hβ hq0 hqβ
    hs_lo_pos hs hM hε hε_le hξ_mem hα_eq hguard_ξ hseq k
  have hEx_eq : (1 - ε) ^ 2 * s_lo / Den = (1 - ε) ^ 2 * s₀ / Den₀ := by
    rw [hDen_eq]; dsimp only [s_lo]
    field_simp [hratio_pos.ne', hDen₀_pos.ne']
  have hExact_eq : subgaussianABKExactRate ε β q K D = (1 - ε) ^ 2 * s₀ / M₀ := by
    have hD2_ne : (24 * D) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith only [hD6] : 0 < 24 * D)).ne'
    rw [subgaussianABKExactRate_def]; dsimp only [s₀, M₀]
    field_simp [hM0_pos.ne', hD2_ne]
  have hR_le : subgaussianABKExactRate ε β q K D ≤ (1 - ε) ^ 2 * s₀ / Den₀ := by
    rw [hExact_eq]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hs0_pos.le) hDen₀_pos hDen₀_le
  have hExact_nn : 0 ≤ subgaussianABKExactRate ε β q K D := by
    rw [hExact_eq]; exact div_nonneg (mul_nonneg (sq_nonneg _) hs0_pos.le) hM0_pos.le
  have hEx_nn : 0 ≤ 1 - subgaussianABKExactRate ε β q K D := by
    have hs0_M0 : s₀ ≤ M₀ := by linarith only [h2s0_le, hs0_pos]
    have h1eps_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith only [hε.1, hε.2]
    have hnum_le : (1 - ε) ^ 2 * s₀ ≤ M₀ :=
      (mul_le_of_le_one_left hs0_pos.le h1eps_le).trans hs0_M0
    have hle1 : subgaussianABKExactRate ε β q K D ≤ 1 := by
      rw [hExact_eq, div_le_one hM0_pos]; exact hnum_le
    exact sub_nonneg.mpr hle1
  have hbase_le :
      1 - ξ * (2 - ξ) * ((1 - ε) ^ 2 * s_lo / Den) ≤ 1 - subgaussianABKRate ε β q K D := by
    rw [hEx_eq, subgaussianABKRate_def]
    have hmul : (1 / 2 : ℝ) * subgaussianABKExactRate ε β q K D ≤
        ξ * (2 - ξ) * ((1 - ε) ^ 2 * s₀ / Den₀) :=
      mul_le_mul hξ_prod hR_le hExact_nn (by linarith only [hξ_prod])
    linarith only [hmul]
  have h0_le_lhs : 0 ≤ 1 - ξ * (2 - ξ) * ((1 - ε) ^ 2 * s_lo / Den) := by
    have h1eps_s_le : (1 - ε) ^ 2 * s_lo ≤ Den := by
      have hsM : 0 ≤ M_hi - s_lo := by linarith only [h2s_le, hs_lo_pos]
      have hden_expand : Den = (M_hi - s_lo) + (1 - ε) ^ 2 * s_lo := by dsimp only [Den]; ring
      linarith only [hsM, hden_expand]
    have h1 : (1 - ε) ^ 2 * s_lo / Den ≤ 1 := (div_le_one hDen_pos).mpr h1eps_s_le
    have h0 : 0 ≤ (1 - ε) ^ 2 * s_lo / Den :=
      div_nonneg (mul_nonneg (sq_nonneg _) hs_lo_pos.le) hDen_pos.le
    have hξ_prod_le : ξ * (2 - ξ) ≤ 1 := by
      rw [show ξ * (2 - ξ) = 1 - (ξ - 1) ^ 2 by ring]
      exact sub_le_self 1 (sq_nonneg _)
    have hprod_le : ξ * (2 - ξ) * ((1 - ε) ^ 2 * s_lo / Den) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hξ_prod_le h0).trans (by rw [one_mul]; exact h1)
    exact sub_nonneg.mpr hprod_le
  refine ⟨hconv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0_le_lhs hbase_le k)
    (sq_nonneg _)), hEx_nn, fun hqm ↦ ?_⟩
  have hξ_one : ξ = 1 := by
    dsimp only [ξ]; rw [hqm, div_self (mul_pos hq_pos hm_pos).ne']
  have hconv' := hconv
  rw [hξ_one, hEx_eq] at hconv'
  have hrate_exact : 1 - 1 * (2 - 1) * ((1 - ε) ^ 2 * s₀ / Den₀) ≤
      1 - subgaussianABKExactRate ε β q K D := by
    rw [one_mul, show (2 - 1 : ℝ) = 1 by norm_num, one_mul]; exact sub_le_sub_left hR_le 1
  exact hconv'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by rw [hξ_one, hEx_eq] at h0_le_lhs; exact h0_le_lhs) hrate_exact k)
    (sq_nonneg _))

/-- **Theorem 1.10 (`\label{thm:subgcase}`)**: high-probability dimension-independent linear
convergence of `QuantileABK` for subgaussian-type random matrices, uniform over all adversarial
corruptions `(b, x_star)` of rate `≤ β`, initial iterates `x₀`, and `IsQuantileABKSeq`
trajectories (including `quantileABKIter`). -/
theorem quantileABK_subgaussian_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D β q : ℝ} (h : IsSubgaussianType μ A K D)
    (hβ0 : 0 ≤ β) (hq0 : β < q) (hqβ : q < 1 - β) (hε_lt : subgaussianEps β q K D < 1)
    (hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ)) :
    let ε := subgaussianEps β q K D
    let α := subgaussianOptAlpha ε β q K D n
    let C := subgaussianABKRate ε β q K D
    0 < C ∧ C ≤ 1 ∧
      1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real {ω |
        ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
          corruptionRate (A ω) b x_star ≤ β →
          ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)), IsQuantileABKSeq (A ω) b q α x₀ x →
          ∀ k : ℕ, ‖x k - x_star‖ ^ 2 ≤ (1 - C) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  intro ε α C
  have hK1 : 1 ≤ K := h.one_le_K hm hn
  have hD6 : (1 / 6 : ℝ) ≤ D := h.one_div_six_le_D hm hn
  have hδ : (q - β) ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hq0, by linarith⟩
  have hε_mem : ε ∈ Set.Ico 0 1 := ⟨subgaussianEps_nonneg hq0 h.D_pos, hε_lt⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_gt : 288 * (Fintype.card (Fin n) : ℝ) < (q - β) * (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    have h1 : haddockPropC1 * (1 / (q - β)) * 1 < (m : ℝ) / (n : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left 1 _)
        (by rw [haddockPropC1_def]; positivity)) hratio
    rw [haddockPropC1_def, mul_one, mul_one_div, div_lt_div_iff₀ (sub_pos.mpr hq0) hn_pos] at h1
    linarith
  have hC_pos : 0 < C := by
    dsimp only [C, subgaussianABKRate, subgaussianABKExactRate]
    have : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
    exact mul_pos (by norm_num) (div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hε_lt))
      (pow_pos (sub_pos.mpr hq0) 3)) (mul_pos this (sq_pos_of_pos (by linarith))))
  have hC_le : C ≤ 1 := by
    obtain ⟨_, h2s0, _⟩ := spectral_envelope_s0_le_M0 hβ0 hq0 hqβ hK1 hD6
    dsimp only [C, subgaussianABKRate, subgaussianABKExactRate]
    have hM0_pos : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
    have hD_pos : 0 < (24 * D) ^ 2 := by positivity
    have h1eps_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε_mem.1, hε_mem.2]
    have hs0_M0 : (q - β) ^ 3 / (24 * D) ^ 2 ≤ 1 + subgaussianOpNormC * K ^ 2 := by linarith
    have hnum_le : (1 - ε) ^ 2 * ((q - β) ^ 3 / (24 * D) ^ 2) ≤
        1 + subgaussianOpNormC * K ^ 2 :=
      (mul_le_of_le_one_left (div_nonneg (pow_nonneg (sub_pos.mpr hq0).le 3) hD_pos.le)
        h1eps_le).trans hs0_M0
    have h_eq : (1 - ε) ^ 2 * (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) =
        (1 - ε) ^ 2 * ((q - β) ^ 3 / (24 * D) ^ 2) / (1 + subgaussianOpNormC * K ^ 2) := by
      field_simp [hM0_pos.ne', hD_pos.ne']
    have h1 : (1 - ε) ^ 2 * (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) ≤
        1 := by
      rw [h_eq, div_le_one hM0_pos]; exact hnum_le
    linarith
  refine ⟨hC_pos, hC_le, ?_⟩
  have hjoint := subgaussian_joint_spectral_bounds_prob hm hn hδ h hratio
  have hexp_le : 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) ≤
      2 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [subgaussianOpNormRate_def, haddockPropC2_def]
    nlinarith [hδ.1, hδ.2, hm_pos]
  have hprob : 1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤
      μ.real {ω | ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) ∧
        ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
          restrictedMinSingularValueSq (A ω) (q - β)} := by
    linarith
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine hprob.trans (measureReal_mono fun ω ⟨hMω, hsω⟩ b x_star x₀ hβω x hxseq k ↦ ?_)
  exact (quantileABK_subgaussian_of_spectral_bounds (A ω) b x_star x₀
    hβω hq0 hqβ hK1 hD6 hε_mem le_rfl (by simpa [Fintype.card_fin] using hm_gt)
    (by simpa [Fintype.card_fin] using hsω) (by simpa [Fintype.card_fin] using hMω)
    (by simpa [Fintype.card_fin] using hxseq) k).1

/-- Exact `q * m ∈ ℕ` specialization of Theorem 1.10 (`\label{thm:subgcase}`, `arxiv_new.tex:836`)
with contraction decrement `subgaussianABKExactRate`. -/
theorem quantileABK_subgaussian_exact_ceil_convergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D β q : ℝ} (h : IsSubgaussianType μ A K D)
    (hβ0 : 0 ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (m : ℝ)) : ℝ) = q * (m : ℝ))
    (hε_lt : subgaussianEps β q K D < 1)
    (hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ)) :
    let ε := subgaussianEps β q K D
    let α := subgaussianOptAlpha ε β q K D n
    let C := subgaussianABKExactRate ε β q K D
    0 < C ∧ C ≤ 1 ∧
      1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real {ω |
        ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
          corruptionRate (A ω) b x_star ≤ β →
          ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)), IsQuantileABKSeq (A ω) b q α x₀ x →
          ∀ k : ℕ, ‖x k - x_star‖ ^ 2 ≤ (1 - C) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  intro ε α C
  have hK1 : 1 ≤ K := h.one_le_K hm hn; have hD6 : (1 / 6 : ℝ) ≤ D := h.one_div_six_le_D hm hn
  have hδ : (q - β) ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hq0, by linarith⟩
  have hε_mem : ε ∈ Set.Ico 0 1 := ⟨subgaussianEps_nonneg hq0 h.D_pos, hε_lt⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_gt : 288 * (Fintype.card (Fin n) : ℝ) < (q - β) * (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left 1 _)
      (by rw [haddockPropC1_def]; positivity)) hratio
    rw [haddockPropC1_def, mul_one, mul_one_div, div_lt_div_iff₀ (sub_pos.mpr hq0) hn_pos] at h1
    linarith
  have hC_pos : 0 < C := by
    dsimp only [C, subgaussianABKExactRate]
    have : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
    exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hε_lt))
      (pow_pos (sub_pos.mpr hq0) 3)) (mul_pos this (sq_pos_of_pos (by linarith)))
  have hC_le : C ≤ 1 := by
    obtain ⟨_, h2s0, _⟩ := spectral_envelope_s0_le_M0 hβ0 hq0 hqβ hK1 hD6
    dsimp only [C, subgaussianABKExactRate]
    have hM0_pos : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
    have hD_pos : 0 < (24 * D) ^ 2 := by positivity
    have h1eps_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε_mem.1, hε_mem.2]
    have hs0_M0 : (q - β) ^ 3 / (24 * D) ^ 2 ≤ 1 + subgaussianOpNormC * K ^ 2 := by linarith
    have hnum_le : (1 - ε) ^ 2 * ((q - β) ^ 3 / (24 * D) ^ 2) ≤
        1 + subgaussianOpNormC * K ^ 2 :=
      (mul_le_of_le_one_left (div_nonneg (pow_nonneg (sub_pos.mpr hq0).le 3) hD_pos.le)
        h1eps_le).trans hs0_M0
    have h_eq : (1 - ε) ^ 2 * (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) =
        (1 - ε) ^ 2 * ((q - β) ^ 3 / (24 * D) ^ 2) / (1 + subgaussianOpNormC * K ^ 2) := by
      field_simp [hM0_pos.ne', hD_pos.ne']
    rw [h_eq, div_le_one hM0_pos]
    exact hnum_le
  refine ⟨hC_pos, hC_le, ?_⟩
  have hjoint := subgaussian_joint_spectral_bounds_prob hm hn hδ h hratio
  have hexp_le : 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) ≤
      2 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [subgaussianOpNormRate_def, haddockPropC2_def]
    nlinarith [hδ.1, hδ.2, hm_pos]
  have hprob : 1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤
      μ.real {ω | ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) ∧
        ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
          restrictedMinSingularValueSq (A ω) (q - β)} := by linarith
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine hprob.trans (measureReal_mono fun ω ⟨hMω, hsω⟩ b x_star x₀ hβω x hxseq k ↦ ?_)
  exact (quantileABK_subgaussian_of_spectral_bounds (A ω) b x_star x₀
    hβω hq0 hqβ hK1 hD6 hε_mem le_rfl (by simpa [Fintype.card_fin] using hm_gt)
    (by simpa [Fintype.card_fin] using hsω) (by simpa [Fintype.card_fin] using hMω)
    (by simpa [Fintype.card_fin] using hxseq) k).2.2 (by simpa [Fintype.card_fin] using hqm)

/-- **Theorem 1.1 (`\label{thm:informalsubgcase}`)**: for any `q ∈ (0, 1)` and subgaussian
model constants `(K, D)`, there exist thresholds `β₀ > 0`, `R₀ > 0`, and a rate `c ∈ (0, 1)`
independent of `(m, n, β)` such that for every `0 ≤ β ≤ β₀`, every `m × n` subgaussian-type
matrix with `m / n > R₀`, and every failure tolerance `η > 0`, for sufficiently large `m`
(`m ≥ M₀`), `QuantileABK` converges at rate `(1 - c)^k` with probability `≥ 1 - η`. -/
theorem quantileABK_informal_subgaussian_convergence {q K D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (β₀ R₀ c : ℝ), 0 < β₀ ∧ β₀ < q ∧ β₀ < 1 - q ∧ 0 < R₀ ∧ 0 < c ∧ c < 1 ∧
      ∀ (η : ℝ), 0 < η → ∃ (M₀ : ℕ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m n : ℕ}, M₀ ≤ m → 1 ≤ n →
        ∀ {A : Ω → Matrix (Fin m) (Fin n) ℝ}, IsSubgaussianType μ A K D → ∀ {β : ℝ},
        0 ≤ β → β ≤ β₀ → R₀ < (m : ℝ) / (n : ℝ) →
        let ε := subgaussianEps β q K D
        let α := subgaussianOptAlpha ε β q K D n
        1 - η ≤ μ.real {ω |
          ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
            corruptionRate (A ω) b x_star ≤ β →
            ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)), IsQuantileABKSeq (A ω) b q α x₀ x →
            ∀ k : ℕ, ‖x k - x_star‖ ^ 2 ≤ (1 - c) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  set d₀ : ℝ := min (q / 2) ((1 - q) / 2)
  have hd₀_pos : 0 < d₀ := lt_min (half_pos hq0) (half_pos (sub_pos.mpr hq1))
  have hd₀_q : d₀ ≤ q / 2 := min_le_left _ _
  have hd₀_1q : d₀ ≤ (1 - q) / 2 := min_le_right _ _
  set K' : ℝ := max 1 K
  set D' : ℝ := max (1 / 6 : ℝ) D
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hD'6 : (1 / 6 : ℝ) ≤ D' := le_max_left _ _
  set M₀f : ℝ := 1 + subgaussianOpNormC * K' ^ 2
  have hM₀_ge : (434 : ℝ) ≤ M₀f := by dsimp only [M₀f]; rw [subgaussianOpNormC_def]; nlinarith
  set W : ℝ := M₀f * (24 * D') ^ 2
  have hW_pos : 0 < W := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  set β₀ : ℝ := min (d₀ / 2) ((1 - q) * (q / 2) ^ 6 / (8 * W ^ 2))
  have hβ₀_pos : 0 < β₀ := lt_min (half_pos hd₀_pos) (div_pos
    (mul_pos (sub_pos.mpr hq1) (pow_pos (half_pos hq0) 6))
    (mul_pos (by norm_num) (sq_pos_of_pos hW_pos)))
  have hβ₀_q : β₀ < q := (min_le_left _ _).trans_lt (by linarith)
  have hβ₀_1q : β₀ < 1 - q := (min_le_left _ _).trans_lt (by linarith)
  set R₀ : ℝ := haddockPropC1 * (1 / (q / 2)) * max 1 (Real.log (D' * K' / (q / 2)))
  have hR₀_pos : 0 < R₀ := by
    dsimp only [R₀]; rw [haddockPropC1_def]
    exact mul_pos (mul_pos (by norm_num) (one_div_pos.mpr (half_pos hq0)))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  set c : ℝ := (1 / 64 : ℝ) * (q ^ 3 / W)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lt1 : c < 1 := by
    have hW1 : (16 * 434 : ℝ) ≤ W := by
      have : (16 : ℝ) ≤ (24 * D') ^ 2 := by nlinarith
      dsimp only [W]; nlinarith
    have hq3_le : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
    dsimp only [c]; rw [mul_div_assoc', div_lt_one (by positivity)]; nlinarith
  refine ⟨β₀, R₀, c, hβ₀_pos, hβ₀_q, hβ₀_1q, hR₀_pos, hc_pos, hc_lt1, fun η hη ↦ ?_⟩
  set r_exp : ℝ := haddockPropC2 * (q / 2)
  have hr_exp_pos : 0 < r_exp := by
    dsimp only [r_exp]; rw [haddockPropC2_def]; exact mul_pos (by norm_num) (half_pos hq0)
  let M_req : ℕ := max 1 (Nat.ceil (max 0 (Real.log (5 / η)) / r_exp) + 1)
  refine ⟨M_req, fun {Ω} _ {μ} _ {m n} hm hn A h {β} hβ0 hβ_le hratio ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 _).trans hm
  have hK1 : 1 ≤ K := h.one_le_K hm1 hn
  have hD6 : (1 / 6 : ℝ) ≤ D := h.one_div_six_le_D hm1 hn
  have hK' : K' = K := max_eq_right hK1
  have hD' : D' = D := max_eq_right hD6
  have hβ_q2 : β ≤ q / 2 := hβ_le.trans ((min_le_left _ _).trans (by linarith))
  have hβ_1q2 : β ≤ (1 - q) / 2 := hβ_le.trans ((min_le_left _ _).trans (by linarith))
  have hq0' : β < q := hβ_le.trans_lt hβ₀_q
  have hqβ' : q < 1 - β := by linarith
  have hqb_ge : q / 2 ≤ q - β := by linarith
  have h1qβ_ge : (1 - q) / 2 ≤ 1 - q - β := by linarith
  have hε_le_half : subgaussianEps β q K D ≤ 1 / 2 := by
    have hsq : subgaussianEps β q K D ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hC3_eq : subgaussianC3 K D = 1 / W ^ 2 := by
        rw [subgaussianC3_def]; dsimp only [W, M₀f]; rw [hK', hD']; ring
      have hdiv_eq : β / (subgaussianC3 K D * (1 - q - β) * (q - β) ^ 6) =
          β * W ^ 2 / ((1 - q - β) * (q - β) ^ 6) := by
        rw [hC3_eq]; field_simp [hW_pos.ne']
      rw [subgaussianEps_sq hβ0 hqβ', hdiv_eq]
      have hden_ge : ((1 - q) / 2) * (q / 2) ^ 6 ≤ (1 - q - β) * (q - β) ^ 6 :=
        mul_le_mul h1qβ_ge (pow_le_pow_left₀ (half_pos hq0).le hqb_ge 6)
          (pow_nonneg (half_pos hq0).le 6) (by linarith)
      have hβ_bd : β ≤ (1 - q) * (q / 2) ^ 6 / (8 * W ^ 2) := hβ_le.trans (min_le_right _ _)
      have hdiv_le : β / ((1 - q - β) * (q - β) ^ 6) ≤
          β / (((1 - q) / 2) * (q / 2) ^ 6) :=
        div_le_div_of_nonneg_left hβ0 (mul_pos (half_pos (sub_pos.mpr hq1))
          (pow_pos (half_pos hq0) 6)) hden_ge
      calc β * W ^ 2 / ((1 - q - β) * (q - β) ^ 6)
          = (β / ((1 - q - β) * (q - β) ^ 6)) * W ^ 2 := by ring
        _ ≤ (β / (((1 - q) / 2) * (q / 2) ^ 6)) * W ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg W)
        _ ≤ (1 / 2 : ℝ) ^ 2 := by
              rw [show (β / (((1 - q) / 2) * (q / 2) ^ 6)) * W ^ 2 =
                W ^ 2 * β / (((1 - q) / 2) * (q / 2) ^ 6) by ring, div_le_iff₀
                (mul_pos (half_pos (sub_pos.mpr hq1)) (pow_pos (half_pos hq0) 6))]
              have h8 : 8 * W ^ 2 * β ≤ (1 - q) * (q / 2) ^ 6 :=
                (mul_le_mul_of_nonneg_left hβ_bd (by positivity)).trans_eq
                  (mul_div_cancel₀ _ (by positivity))
              linarith
    exact (sq_le_sq₀ (subgaussianEps_nonneg hq0' h.D_pos) (by norm_num)).mp hsq
  have hε_lt : subgaussianEps β q K D < 1 := hε_le_half.trans_lt (by norm_num)
  have hratio_gt : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ) := by
    have h1div : 1 / (q - β) ≤ 1 / (q / 2) :=
      div_le_div_of_nonneg_left zero_le_one (half_pos hq0) hqb_ge
    have hlog_le : Real.log (D * K / (q - β)) ≤ Real.log (D * K / (q / 2)) :=
      Real.log_le_log (div_pos (mul_pos h.D_pos h.K_pos) (sub_pos.mpr hq0'))
        (div_le_div_of_nonneg_left (mul_nonneg h.D_pos.le h.K_pos.le) (half_pos hq0) hqb_ge)
    have hR_le : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) ≤ R₀ := by
      dsimp only [R₀]; rw [haddockPropC1_def, hK', hD']
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1div (by norm_num))
        (max_le_max_left 1 hlog_le) (by positivity) (by positivity)
    exact hR_le.trans_lt hratio
  obtain ⟨_, hC_le, hmain⟩ :=
    quantileABK_subgaussian_convergence hm1 hn h hβ0 hq0' hqβ' hε_lt hratio_gt
  have hc_le_C : c ≤ subgaussianABKRate (subgaussianEps β q K D) β q K D := by
    have h1eps : (1 / 4 : ℝ) ≤ (1 - subgaussianEps β q K D) ^ 2 := by nlinarith
    have hqb3 : (q / 2) ^ 3 ≤ (q - β) ^ 3 := pow_le_pow_left₀ (half_pos hq0).le hqb_ge 3
    have hc_eq : c = (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (q / 2) ^ 3 / W) := by dsimp only [c]; ring
    rw [hc_eq, subgaussianABKRate_def, subgaussianABKExactRate_def,
      show (1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2 = W by
        dsimp only [W, M₀f]; rw [hK', hD']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul h1eps hqb3 (pow_nonneg (half_pos hq0).le 3) (sq_nonneg _)) hW_pos.le)
      (by norm_num)
  have hexp_tail : 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ η := by
    have hm_gt_log : max 0 (Real.log (5 / η)) / r_exp < (m : ℝ) := by
      have h1 : max 0 (Real.log (5 / η)) / r_exp <
          (Nat.ceil (max 0 (Real.log (5 / η)) / r_exp) + 1 : ℕ) :=
        (Nat.le_ceil _).trans_lt (by push_cast; linarith)
      exact h1.trans_le (by exact_mod_cast (le_max_right 1 _).trans hm)
    have hr_m : Real.log (5 / η) < r_exp * (m : ℝ) :=
      (le_max_right 0 _).trans_lt
        (mul_comm (m : ℝ) r_exp ▸ (div_lt_iff₀ hr_exp_pos).mp hm_gt_log)
    have h5_eta : 5 * Real.exp (-(r_exp * (m : ℝ))) < η := by
      have h := Real.exp_lt_exp.mpr (by linarith : -(r_exp * (m : ℝ)) < -Real.log (5 / η))
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos (by norm_num : (0 : ℝ) < 5) hη)] at h
      calc 5 * Real.exp (-(r_exp * (m : ℝ))) = 5 * (Real.exp (r_exp * (m : ℝ)))⁻¹ := by
            rw [Real.exp_neg]
        _ < 5 * (5 / η)⁻¹ := by linarith
        _ = η := by field_simp [hη.ne']
    have hexp_mono : -haddockPropC2 * (q - β) * (m : ℝ) ≤ -(r_exp * (m : ℝ)) := by
      dsimp only [r_exp]; rw [haddockPropC2_def]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_mono) (by norm_num)).trans
      h5_eta.le
  have h1c_le : 1 - subgaussianABKRate (subgaussianEps β q K D) β q K D ≤ 1 - c := by linarith
  have hC_nn : 0 ≤ 1 - subgaussianABKRate (subgaussianEps β q K D) β q K D :=
    sub_nonneg.mpr hC_le
  refine (by linarith : 1 - η ≤ 1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ))).trans
    (hmain.trans (measureReal_mono fun ω hω b x_star x₀ hβω x hxseq k ↦ ?_))
  exact (hω b x_star x₀ hβω x hxseq k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC_nn h1c_le k) (sq_nonneg _))

end SubgaussianABK

/-! ### 2. Concrete Numerical Rate Check (`arxiv_new.tex:568`) -/

section NumericalExample

/-- Line `568` (`C_q = 0.0287`): `(1 - 0.0287)^k < 0.1` for all `k ≥ 80`, giving a `> 10×`
drop in squared Euclidean distance within `80` iterations. -/
theorem one_sub_rate_pow_80_lt_one_tenth :
    ∀ k : ℕ, 80 ≤ k → (1 - (287 / 10000 : ℝ)) ^ k < 1 / 10 := by
  intro k hk
  have h80 : (1 - (287 / 10000 : ℝ)) ^ 80 < 1 / 10 := by norm_num
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt h80

/-- Contrast for line `568`: `(1 / 10)^2 < (1 - 0.0287)^k` for all `k ≤ 80`, so the unsquared
norm bound `√((1 - 0.0287)^k)` remains strictly above `1 / 10` over the first `80` iterations. -/
theorem one_hundredth_lt_one_sub_rate_pow_80 :
    ∀ k : ℕ, k ≤ 80 → (1 / 10 : ℝ) ^ 2 < (1 - (287 / 10000 : ℝ)) ^ k := by
  intro k hk
  have h80 : (1 / 10 : ℝ) ^ 2 < (1 - (287 / 10000 : ℝ)) ^ 80 := by norm_num
  exact h80.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

end NumericalExample

end Papers.arxiv_2206_12554

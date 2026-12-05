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

public import Papers.arxiv_2206_12554.SubgaussianConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subgaussian QuantileRK Convergence, Speedup Comparison, Errata, and Joint Witness

High-probability `O(1/n)` convergence of `QuantileRK` on subgaussian-type random matrices
(`\label{thm:qrkconv}`, Theorem 1.6), the linear-in-`n` speedup comparison with `QuantileABK`
(Remark `847–848`), erratum counterexamples for Theorems 1.10 and 1.6, and a joint non-degenerate
corrupted witness on `uniformSphereRandomMatrix3` under standard Lean axioms (`arXiv:2206.12554`).

## Main declarations

* **Subgaussian QuantileRK (`\label{thm:qrkconv}`)**: `subgaussianQuantileRKRateCoeff`,
  `subgaussianQuantileRKRateCoeff_pos_iff`, `subgaussian_quantileRK_block_convergence`,
  `subgaussian_quantileRK_reject_convergence`, `subgaussian_quantileRK_poly_beta_sufficient`,
  `subgaussian_quantileRK_convergence_of_poly_beta`,
  `subgaussian_quantileRK_convergence_of_poly_beta_uniform`.
* **Speedup comparison (Remark `847–848`)**:
  `quantileABK_vs_quantileRK_subgaussian_rate_comparison`.
* **Erratum counterexamples**: `subgaussianPrintedEps`, `not_printed_subgaussianEps_cor_subst`,
  `not_qrkconv_without_pow_k`.
* **Joint intended-domain witness**: `subgaussian_convergence_joint_witness`.

## Source correspondence

`arxiv_new.tex` (`arXiv:2206.12554`): `\label{thm:qrkconv}`
(Theorem 1.6), `\label{eq:betacondition}` (line `551`), and Remark `847–848`.

## Formalization notes

1. `\label{eq:betacondition}` (`arxiv_new.tex:551`) prints `ε = β / (C_3 (1 - q + β)(q - β)^6)`
   with sign typo `1 - q + β` and a missing square root (`not_printed_subgaussianEps_cor_subst`).
2. `\label{thm:qrkconv}` (`arxiv_new.tex:481`) omits the exponent `^k` on `(1 - C_q / n)`
   (`not_qrkconv_without_pow_k`), which fails at `k = 0` for any `x₀ ≠ x_star` and `C_q > 0`.
3. `\label{thm:qrkconv}` (`arxiv_new.tex:483`) prints `β ≤ min(c_1 q^2, 1 - q)` and `m ≥ C n`
   (missing the `1 / √(log(1/q))` factor in Haddock et al. and failing on general
   `IsSubgaussianType` matrices without stronger density/quantile assumptions); the scoped
   `O(q^6 (1 - q))` polynomial regime from Theorem 1.7 + Proposition 3.5 is formalized above, and
   `SubgaussianQuantileRKCounterexample` refutes the printed `β ≤ min(c_1 q^2, 1 - q)` claim.
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator ProbabilityTheory

/-! ### 1. Theorem 1.6 (`\label{thm:qrkconv}`) and Factor-of-`n` Speedup (`847–848`) -/

section SubgaussianQRK

/-- Subgaussian `O(1 / n)` rate numerator `C'_{q, β, K, D}` for QuantileRK
(`\label{thm:qrkconv}`). -/
noncomputable def subgaussianQuantileRKRateCoeff (β q K D : ℝ) : ℝ :=
  (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) -
    ((1 + subgaussianOpNormC * K ^ 2) / q) *
      (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β))

theorem subgaussianQuantileRKRateCoeff_def (β q K D : ℝ) :
    subgaussianQuantileRKRateCoeff β q K D = (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) -
      ((1 + subgaussianOpNormC * K ^ 2) / q) *
        (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) := by rfl

theorem subgaussianQuantileRKRateCoeff_pos_iff {β q K D : ℝ} (hβq : β < q) (hq0 : 0 < q) :
    0 < subgaussianQuantileRKRateCoeff β q K D ↔
      (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
        (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) := by
  have hqb : 0 < q - β := sub_pos.mpr hβq
  set E := 2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)
  set M₀ := 1 + subgaussianOpNormC * K ^ 2
  have hM₀ : 0 < M₀ := by dsimp only [M₀]; rw [subgaussianOpNormC_def]; positivity
  rw [subgaussianQuantileRKRateCoeff_def, sub_pos]
  constructor <;> intro h
  · rw [show (q - β) ^ 3 / (M₀ * (24 * D) ^ 2) =
      (q ^ 2 / ((q - β) * M₀)) * ((q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2)) by
      field_simp [hq0.ne', hqb.ne', hM₀.ne']]
    calc (q / (q - β)) * E = (q ^ 2 / ((q - β) * M₀)) * ((M₀ / q) * E) := by
          field_simp [hq0.ne', hqb.ne', hM₀.ne']
      _ < _ := mul_lt_mul_of_pos_left h (div_pos (sq_pos_of_pos hq0) (mul_pos hqb hM₀))
  · rw [show (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) =
      ((q - β) * M₀ / q ^ 2) * ((q - β) ^ 3 / (M₀ * (24 * D) ^ 2)) by
      field_simp [hq0.ne', hqb.ne', hM₀.ne']]
    calc (M₀ / q) * E = ((q - β) * M₀ / q ^ 2) * ((q / (q - β)) * E) := by
          field_simp [hq0.ne', hqb.ne', hM₀.ne']
      _ < _ := mul_lt_mul_of_pos_left h (div_pos (mul_pos hqb hM₀) (sq_pos_of_pos hq0))

private lemma steinerbergerRate_ge_subgaussian {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {β q K D : ℝ} (hβ0 : 0 ≤ β) (hβq : β < q)
    (hq0 : 0 < q) (hqβ : q < 1 - β) (hm_pos : 0 < (Fintype.card m : ℝ))
    (hn_pos : 0 < (Fintype.card n : ℝ))
    (hs : ((q - β) ^ 3 / (24 * D) ^ 2) * ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) ≤
      restrictedMinSingularValueSq A (q - β))
    (hM : ‖A‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) *
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) :
    subgaussianQuantileRKRateCoeff β q K D / (Fintype.card n : ℝ) ≤ steinerbergerRate A β q := by
  have hqb : 0 < q - β := sub_pos.mpr hβq
  have h1qβ : 0 < 1 - q - β := by linarith
  set E := 2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  rw [steinerbergerRate_def, subgaussianQuantileRKRateCoeff_def]
  have h1 : (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) / (Fintype.card n : ℝ) ≤
      (q - β) * (restrictedMinSingularValueSq A (q - β) / (q ^ 2 * (Fintype.card m : ℝ))) := by
    calc (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) / (Fintype.card n : ℝ)
        = (q - β) * (((q - β) ^ 3 / (24 * D) ^ 2 * ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) /
            (q ^ 2 * (Fintype.card m : ℝ))) := by
          field_simp [hq0.ne', hm_pos.ne', hn_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hs (mul_nonneg (sq_nonneg q) hm_pos.le)) hqb.le
  have h2 : (‖A‖ ^ 2 / (q * (Fintype.card m : ℝ))) * E ≤
      (((1 + subgaussianOpNormC * K ^ 2) / q) * E) / (Fintype.card n : ℝ) := by
    calc (‖A‖ ^ 2 / (q * (Fintype.card m : ℝ))) * E
        ≤ (((1 + subgaussianOpNormC * K ^ 2) *
            ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) /
            (q * (Fintype.card m : ℝ))) * E :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM (by positivity)) hE
      _ = (((1 + subgaussianOpNormC * K ^ 2) / q) * E) / (Fintype.card n : ℝ) := by
          field_simp [hq0.ne', hm_pos.ne', hn_pos.ne']
  rw [sub_div]; linarith

private lemma qrk_block_convergence_of_spectral {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x_star x₀ : EuclideanSpace ℝ (Fin n)}
    {K D β q : ℝ}
    (hunit : A.HasUnitNormRows) (hβ0 : 0 ≤ β) (hβω : corruptionRate A b x_star ≤ β) (hq0 : β < q)
    (hqβ : q < 1 - β)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2))
    (hm_gt : 288 < q * (m : ℝ))
    (hs : ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
      restrictedMinSingularValueSq A (q - β))
    (hM : ‖A‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ))) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ k).toMeasure ≤
      (1 - ((1 / 2 : ℝ) * subgaussianQuantileRKRateCoeff β q K D) / (n : ℝ)) ^ k *
        ‖x₀ - x_star‖ ^ 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq_pos : 0 < q := hβ0.trans_lt hq0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_card : 0 < (Fintype.card (Fin m) : ℝ) := by simpa only [Fintype.card_fin] using hm_pos
  have hn_card : 0 < (Fintype.card (Fin n) : ℝ) := by simpa only [Fintype.card_fin] using hn_pos
  have hs_card : ((q - β) ^ 3 / (24 * D) ^ 2) *
      ((Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) ≤
      restrictedMinSingularValueSq A (q - β) := by simpa only [Fintype.card_fin] using hs
  have hM_card : ‖A‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) *
      ((Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) := by
    simpa only [Fintype.card_fin] using hM
  have hrate_ge := steinerbergerRate_ge_subgaussian (A := A) hβ0 hq0 hq_pos hqβ
    hm_card hn_card hs_card hM_card
  have hC_pos : 0 < subgaussianQuantileRKRateCoeff β q K D :=
    (subgaussianQuantileRKRateCoeff_pos_iff hq0 hq_pos).mpr hcond
  have hcondω : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 :=
    (steinerbergerRate_pos_iff hunit.ne_zero hq_pos hq0).mp
      ((div_pos hC_pos hn_card).trans_le hrate_ge)
  have hconv := (steinerberger_quantileRK_block_general_convergence hunit hβω hq0 hqβ hcondω x₀ k).2
  set ξ_blk : ℝ := q * (Fintype.card (Fin m) : ℝ) /
    (Nat.ceil (q * (Fintype.card (Fin m) : ℝ)) : ℝ)
  have hceil_pos : (0 : ℝ) < Nat.ceil (q * (m : ℝ)) := by
    have := Nat.le_ceil (q * (m : ℝ)); linarith only [this, hm_gt]
  have hξ_ge : (1 / 2 : ℝ) ≤ ξ_blk := by
    have h1 : (1 / 2 : ℝ) ≤ q * (m : ℝ) / (Nat.ceil (q * (m : ℝ)) : ℝ) := by
      rw [le_div_iff₀ hceil_pos]
      linarith only [Nat.ceil_lt_add_one (mul_nonneg hq_pos.le hm_pos.le), hm_gt]
    simpa only [ξ_blk, Fintype.card_fin] using h1
  have hρ_nn : 0 ≤ 1 - ξ_blk * steinerbergerRate A β q := by
    let y₀ : EuclideanSpace ℝ (Fin n) := x_star + EuclideanSpace.single ⟨0, hn⟩ 1
    have h1 := (steinerberger_quantileRK_block_general_convergence hunit hβω hq0 hqβ hcondω y₀ 1).2
    have hnorm : ‖y₀ - x_star‖ = 1 := by
      rw [show y₀ - x_star = EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) by dsimp only [y₀]; abel]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
    rw [pow_one, hnorm, one_pow, mul_one] at h1
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans h1
  have hrate_ge' : subgaussianQuantileRKRateCoeff β q K D / (n : ℝ) ≤ steinerbergerRate A β q := by
    simpa only [Fintype.card_fin] using hrate_ge
  have hprod_ge : ((1 / 2 : ℝ) * subgaussianQuantileRKRateCoeff β q K D) / (n : ℝ) ≤
      ξ_blk * steinerbergerRate A β q := by
    calc ((1 / 2 : ℝ) * subgaussianQuantileRKRateCoeff β q K D) / (n : ℝ)
        = (1 / 2 : ℝ) * (subgaussianQuantileRKRateCoeff β q K D / (n : ℝ)) := by ring
      _ ≤ ξ_blk * steinerbergerRate A β q :=
          mul_le_mul hξ_ge hrate_ge' (div_nonneg hC_pos.le hn_pos.le) (by linarith only [hξ_ge])
  exact hconv.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hρ_nn (sub_le_sub_left hprod_ge 1) k) (sq_nonneg _))

private lemma qrk_reject_convergence_of_spectral {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x_star x₀ : EuclideanSpace ℝ (Fin n)}
    {K D β q : ℝ}
    (hunit : A.HasUnitNormRows) (hβ0 : 0 ≤ β) (hβω : corruptionRate A b x_star ≤ β) (hq0 : β < q)
    (hqβ : q < 1 - β)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2))
    (hs : ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
      restrictedMinSingularValueSq A (q - β))
    (hM : ‖A‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ))) (k : ℕ) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ k).toMeasure ≤
      (1 - (q * subgaussianQuantileRKRateCoeff β q K D) / (n : ℝ)) ^ k *
        ‖x₀ - x_star‖ ^ 2 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hq_pos : 0 < q := hβ0.trans_lt hq0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_card : 0 < (Fintype.card (Fin m) : ℝ) := by simpa only [Fintype.card_fin] using hm_pos
  have hn_card : 0 < (Fintype.card (Fin n) : ℝ) := by simpa only [Fintype.card_fin] using hn_pos
  have hs_card : ((q - β) ^ 3 / (24 * D) ^ 2) *
      ((Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) ≤
      restrictedMinSingularValueSq A (q - β) := by simpa only [Fintype.card_fin] using hs
  have hM_card : ‖A‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) *
      ((Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) := by
    simpa only [Fintype.card_fin] using hM
  have hrate_ge := steinerbergerRate_ge_subgaussian (A := A) hβ0 hq0 hq_pos hqβ
    hm_card hn_card hs_card hM_card
  have hC_pos : 0 < subgaussianQuantileRKRateCoeff β q K D :=
    (subgaussianQuantileRKRateCoeff_pos_iff hq0 hq_pos).mpr hcond
  have hcondω : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 :=
    (steinerbergerRate_pos_iff hunit.ne_zero hq_pos hq0).mp
      ((div_pos hC_pos hn_card).trans_le hrate_ge)
  have hconv := (steinerberger_quantileRK_reject_convergence hunit hβω hq0 hqβ hcondω x₀ k).2
  have hρ_nn : 0 ≤ 1 - q * steinerbergerRate A β q := by
    let y₀ : EuclideanSpace ℝ (Fin n) := x_star + EuclideanSpace.single ⟨0, hn⟩ 1
    have h1 := (steinerberger_quantileRK_reject_convergence hunit hβω hq0 hqβ hcondω y₀ 1).2
    have hnorm : ‖y₀ - x_star‖ = 1 := by
      rw [show y₀ - x_star = EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) by dsimp only [y₀]; abel]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
    rw [pow_one, hnorm, one_pow, mul_one] at h1
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans h1
  have hrate_ge' : subgaussianQuantileRKRateCoeff β q K D / (n : ℝ) ≤ steinerbergerRate A β q := by
    simpa only [Fintype.card_fin] using hrate_ge
  have hprod_ge : (q * subgaussianQuantileRKRateCoeff β q K D) / (n : ℝ) ≤
      q * steinerbergerRate A β q :=
    (by ring : (q * subgaussianQuantileRKRateCoeff β q K D) / (n : ℝ) =
      q * (subgaussianQuantileRKRateCoeff β q K D / (n : ℝ))).symm ▸
        mul_le_mul_of_nonneg_left hrate_ge' hq_pos.le
  exact hconv.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hρ_nn (sub_le_sub_left hprod_ge 1) k) (sq_nonneg _))

private lemma subgaussian_joint_spectral_bounds_five_exp_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D)
    (hratio : haddockPropC1 * (1 / δ) * max 1 (Real.log (D * K / δ)) < (m : ℝ) / (n : ℝ)) :
    1 - 5 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤
      μ.real {ω | ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) ∧
        (δ ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
          restrictedMinSingularValueSq (A ω) δ} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp_le : 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) ≤
      2 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [subgaussianOpNormRate_def, haddockPropC2_def]
    nlinarith [hδ.1, hδ.2, hm_pos]
  linarith only [hexp_le, subgaussian_joint_spectral_bounds_prob hm hn hδ h hratio]

/-- **Theorem 1.6 (`\label{thm:qrkconv}`, accepted-block QuantileRK)**: under `hcond` and the
aspect-ratio threshold `hratio`, with probability `≥ 1 - 5 * exp(-haddockPropC2 * (q - β) * m)`,
accepted-block `QuantileRK` contracts at rate `1 - ((1 / 2) * subgaussianQuantileRKRateCoeff) / n`
uniformly over `(b, x_star)` with `corruptionRate ≤ β`, `x₀`, and `k`. -/
theorem subgaussian_quantileRK_block_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D β q : ℝ} (h : IsSubgaussianType μ A K D)
    (hβ0 : 0 ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2))
    (hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ)) :
    let C' := (1 / 2 : ℝ) * subgaussianQuantileRKRateCoeff β q K D
    0 < C' ∧ 1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real {ω |
      ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
        corruptionRate (A ω) b x_star ≤ β →
        ∀ k : ℕ, ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF (A ω) b q x₀ k).toMeasure ≤
          (1 - C' / (n : ℝ)) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  intro C'
  have hq_pos : 0 < q := hβ0.trans_lt hq0
  have hδ : (q - β) ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hq0, by linarith⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC'_pos : 0 < C' := mul_pos (by norm_num)
    ((subgaussianQuantileRKRateCoeff_pos_iff hq0 hq_pos).mpr hcond)
  have hqm_gt : 288 < q * (m : ℝ) := by
    have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left 1 _)
      (by rw [haddockPropC1_def]; positivity)) hratio
    rw [haddockPropC1_def, mul_one, mul_one_div, div_lt_div_iff₀ (sub_pos.mpr hq0) hn_pos] at h1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hqb_le : (q - β) * (m : ℝ) ≤ q * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    nlinarith
  have hprob := subgaussian_joint_spectral_bounds_five_exp_prob hm hn hδ h hratio
  refine ⟨hC'_pos, hprob.trans (measureReal_mono fun ω ⟨hMω, hsω⟩ b x_star x₀ hβω k ↦ ?_)⟩
  exact qrk_block_convergence_of_spectral hm hn (Matrix.hasUnitNormRows_iff.mpr (h.norm_rowLp ω))
    hβ0 hβω hq0 hqβ hcond hqm_gt hsω hMω k

/-- **Theorem 1.6 (`\label{thm:qrkconv}`, rejection-sampling QuantileRK)**: under `hcond` and
`hratio`, with probability `≥ 1 - 5 * exp(-haddockPropC2 * (q - β) * m)`,
`quantileRKRejectIterPMF` contracts at rate `1 - (q * subgaussianQuantileRKRateCoeff) / n` with
exponent `^k`. -/
theorem subgaussian_quantileRK_reject_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D β q : ℝ} (h : IsSubgaussianType μ A K D)
    (hβ0 : 0 ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2))
    (hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ)) :
    let C' := q * subgaussianQuantileRKRateCoeff β q K D
    0 < C' ∧ 1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real {ω |
      ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
        corruptionRate (A ω) b x_star ≤ β →
        ∀ k : ℕ, ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF (A ω) b q x₀ k).toMeasure ≤
          (1 - C' / (n : ℝ)) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  intro C'
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hq_pos : 0 < q := hβ0.trans_lt hq0
  have hδ : (q - β) ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hq0, by linarith⟩
  have hC'_pos : 0 < C' :=
    mul_pos hq_pos ((subgaussianQuantileRKRateCoeff_pos_iff hq0 hq_pos).mpr hcond)
  have hprob := subgaussian_joint_spectral_bounds_five_exp_prob hm hn hδ h hratio
  refine ⟨hC'_pos, hprob.trans (measureReal_mono fun ω ⟨hMω, hsω⟩ b x_star x₀ hβω k ↦ ?_)⟩
  exact qrk_reject_convergence_of_spectral hn (Matrix.hasUnitNormRows_iff.mpr (h.norm_rowLp ω))
    hβ0 hβω hq0 hqβ hcond hsω hMω k

/-- Explicit polynomial corruption threshold `β ≤ c_{K,D} * q^6 * (1 - q)` guaranteeing
Steinerberger's subgaussian QuantileRK convergence condition with `C'_{q,β,K,D} ≥ c * q^2 / D^2`. -/
theorem subgaussian_quantileRK_poly_beta_sufficient {K D β q : ℝ} (hK1 : 1 ≤ K)
    (hD6 : (1 / 6 : ℝ) ≤ D) (hβ0 : 0 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hβ_poly : β ≤ (1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4)) *
      q ^ 6 * (1 - q)) :
    β < q ∧ q < 1 - β ∧
      (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) ≤
        (1 / 2 : ℝ) * ((q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2)) ∧
      (81 / 512 : ℝ) * q ^ 2 / (24 * D) ^ 2 ≤ subgaussianQuantileRKRateCoeff β q K D := by
  set M₀ := 1 + subgaussianOpNormC * K ^ 2
  have hM₀_ge : (434 : ℝ) ≤ M₀ := by dsimp only [M₀]; rw [subgaussianOpNormC_def]; nlinarith
  have h4D : 4 ≤ 24 * D := by linarith
  have hW_pos : 0 < M₀ * (24 * D) ^ 2 := by positivity
  set c_p : ℝ := 1 / (600 * M₀ ^ 2 * (24 * D) ^ 4)
  have hc_p_pos : 0 < c_p := by dsimp only [c_p]; positivity
  have hc_p_lt : c_p ≤ 1 / 4 := by
    dsimp only [c_p]; rw [div_le_iff₀ (by positivity)]
    have hD2 : (16 : ℝ) ≤ (24 * D) ^ 2 := by nlinarith only [h4D]
    have hD4 : (256 : ℝ) ≤ (24 * D) ^ 4 := by nlinarith only [hD2]
    have hM2 : (1 : ℝ) ≤ M₀ ^ 2 := by nlinarith only [hM₀_ge]
    nlinarith only [hD4, hM2]
  have hq6_le : q ^ 6 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hβ_q4 : β ≤ (1 / 4 : ℝ) * q := by
    calc β ≤ c_p * q ^ 6 * (1 - q) := hβ_poly
      _ ≤ (1 / 4 : ℝ) * 1 * 1 * q := by
          have : c_p * q ^ 6 * (1 - q) = (c_p * (q ^ 5 * (1 - q))) * q := by ring
          have hq5_le : q ^ 5 ≤ 1 := pow_le_one₀ hq0.le hq1.le
          have hm1 : c_p * (q ^ 5 * (1 - q)) ≤ 1 / 4 := by
            nlinarith [mul_nonneg (pow_nonneg hq0.le 5) h1q_pos.le, hc_p_pos]
          nlinarith
      _ = (1 / 4 : ℝ) * q := by ring
  have hβ_1q4 : β ≤ (1 / 4 : ℝ) * (1 - q) := by
    calc β ≤ c_p * q ^ 6 * (1 - q) := hβ_poly
      _ ≤ (1 / 4 : ℝ) * 1 * (1 - q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc_p_lt hq6_le (pow_nonneg hq0.le 6) (by norm_num))
            h1q_pos.le
      _ = (1 / 4 : ℝ) * (1 - q) := by ring
  have hβq : β < q := hβ_q4.trans_lt (by linarith)
  have hqβ : q < 1 - β := by linarith
  have hqb_ge : (3 / 4 : ℝ) * q ≤ q - β := by linarith
  have h1qβ_ge : (3 / 4 : ℝ) * (1 - q) ≤ 1 - q - β := by linarith
  have hqb_pos : 0 < q - β := sub_pos.mpr hβq
  have h1qβ_pos : 0 < 1 - q - β := by linarith
  set θ := β / (1 - q - β)
  have hθ_nn : 0 ≤ θ := div_nonneg hβ0 h1qβ_pos.le
  have hθ_le : θ ≤ (4 / 3 : ℝ) * c_p * q ^ 6 := by
    calc θ ≤ β / ((3 / 4 : ℝ) * (1 - q)) :=
          div_le_div_of_nonneg_left hβ0 (by positivity) h1qβ_ge
      _ ≤ (c_p * q ^ 6 * (1 - q)) / ((3 / 4 : ℝ) * (1 - q)) :=
          div_le_div_of_nonneg_right hβ_poly (by positivity)
      _ = (4 / 3 : ℝ) * c_p * q ^ 6 := by field_simp [h1q_pos.ne']
  have hθ_le1 : θ ≤ 1 := hθ_le.trans (by nlinarith)
  have hsqrt_θ : Real.sqrt β / Real.sqrt (1 - q - β) = Real.sqrt θ := by
    rw [Real.sqrt_div hβ0]
  have hE_le : 2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β) ≤ 3 * Real.sqrt θ := by
    rw [mul_div_assoc, hsqrt_θ]
    have hθ_le_sqrt : θ ≤ Real.sqrt θ := by
      have := Real.mul_self_sqrt hθ_nn
      nlinarith [Real.sqrt_nonneg θ, Real.sqrt_le_one.mpr hθ_le1]
    linarith
  have hq_div_le : q / (q - β) ≤ 4 / 3 := by
    rw [div_le_iff₀ hqb_pos]; linarith
  have hsqrt_bd :
      Real.sqrt ((4 / 3 : ℝ) * c_p) * (M₀ * (24 * D) ^ 2) = Real.sqrt (1 / 450 : ℝ) := by
    have hcp_eq : (4 / 3 : ℝ) * c_p = (1 / 450 : ℝ) / (M₀ * (24 * D) ^ 2) ^ 2 := by
      dsimp only [c_p]; ring_nf
    rw [hcp_eq, Real.sqrt_div (by norm_num), Real.sqrt_sq hW_pos.le, div_mul_cancel₀ _ hW_pos.ne']
  have hsq_num : (4 : ℝ) * Real.sqrt (1 / 450 : ℝ) ≤ (27 / 128 : ℝ) := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hLHS_le : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) ≤
      (1 / 2 : ℝ) * ((q - β) ^ 3 / (M₀ * (24 * D) ^ 2)) := by
    have hsqrt_bd' : Real.sqrt θ ≤ Real.sqrt ((4 / 3 : ℝ) * c_p) * q ^ 3 := by
      have := Real.sqrt_le_sqrt hθ_le
      rwa [show (4 / 3 : ℝ) * c_p * q ^ 6 = ((4 / 3 : ℝ) * c_p) * (q ^ 3) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hq0.le 3)] at this
    have h1 : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) ≤
        4 * Real.sqrt ((4 / 3 : ℝ) * c_p) * q ^ 3 := by
      calc (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β))
          ≤ (4 / 3 : ℝ) * (3 * Real.sqrt θ) :=
            mul_le_mul hq_div_le hE_le (by positivity) (by norm_num)
        _ = 4 * Real.sqrt θ := by ring
        _ ≤ 4 * (Real.sqrt ((4 / 3 : ℝ) * c_p) * q ^ 3) :=
            mul_le_mul_of_nonneg_left hsqrt_bd' (by norm_num)
        _ = 4 * Real.sqrt ((4 / 3 : ℝ) * c_p) * q ^ 3 := by ring
    have h2 : 4 * Real.sqrt ((4 / 3 : ℝ) * c_p) ≤ (27 / 128 : ℝ) / (M₀ * (24 * D) ^ 2) := by
      rw [le_div_iff₀ hW_pos, mul_assoc, hsqrt_bd]; exact hsq_num
    have hqb3 : (27 / 64 : ℝ) * q ^ 3 ≤ (q - β) ^ 3 := by
      calc (27 / 64 : ℝ) * q ^ 3 = ((3 / 4 : ℝ) * q) ^ 3 := by ring
        _ ≤ (q - β) ^ 3 := pow_le_pow_left₀ (by positivity) hqb_ge 3
    calc (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β))
        ≤ 4 * Real.sqrt ((4 / 3 : ℝ) * c_p) * q ^ 3 := h1
      _ ≤ ((27 / 128 : ℝ) / (M₀ * (24 * D) ^ 2)) * q ^ 3 :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0.le 3)
      _ = (1 / 2 : ℝ) * (((27 / 64 : ℝ) * q ^ 3) / (M₀ * (24 * D) ^ 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((q - β) ^ 3 / (M₀ * (24 * D) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqb3 hW_pos.le) (by norm_num)
  refine ⟨hβq, hqβ, hLHS_le, ?_⟩
  set E := 2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)
  have hrewrite : (M₀ / q) * E = ((q - β) * M₀ / q ^ 2) * ((q / (q - β)) * E) := by
    field_simp [hq0.ne', hqb_pos.ne', hM₀_ge]
  have hE_upper : (M₀ / q) * E ≤ (1 / 2 : ℝ) * ((q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2)) := by
    rw [hrewrite]
    have hpre := mul_le_mul_of_nonneg_left hLHS_le (by positivity : 0 ≤ (q - β) * M₀ / q ^ 2)
    refine hpre.trans_eq ?_
    have hM₀_ne : M₀ ≠ 0 := by linarith
    field_simp [hq0.ne', hM₀_ne]
  have hqb4 : (81 / 256 : ℝ) * q ^ 4 ≤ (q - β) ^ 4 := by
    calc (81 / 256 : ℝ) * q ^ 4 = ((3 / 4 : ℝ) * q) ^ 4 := by ring
      _ ≤ (q - β) ^ 4 := pow_le_pow_left₀ (by positivity) hqb_ge 4
  rw [subgaussianQuantileRKRateCoeff_def]
  calc (81 / 512 : ℝ) * q ^ 2 / (24 * D) ^ 2
      = (1 / 2 : ℝ) * (((81 / 256 : ℝ) * q ^ 4) / (q ^ 2 * (24 * D) ^ 2)) := by
          field_simp [hq0.ne']; ring
    _ ≤ (1 / 2 : ℝ) * ((q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqb4 (by positivity)) (by norm_num)
    _ ≤ (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) - (M₀ / q) * E := by linarith

/-- Closed-form polynomial-threshold Theorem 1.6 (`\label{thm:qrkconv}`, scoped regime):
combining Theorem 1.7 with Proposition 3.5 and Theorem 3.7 yields convergence in the scoped regime
`β ≤ (1 / (600 * (1 + 433 K^2)^2 * (24 D)^4)) * q^6 * (1 - q)` (stricter than the printed
`β ≤ min(c_1 q^2, 1 - q)` in `arxiv_new.tex:483`, which omits a `1 / √(log(1/q))` factor and fails
on general `IsSubgaussianType` matrices) under `hratio`, giving rate lower bound
`(81 / 512) * q^2 / (24 D)^2 ≤ C'` for both `quantileRKBlockIterPMF` and
`quantileRKRejectIterPMF` with probability `≥ 1 - 5 exp(-haddockPropC2 * (q - β) * m)`. -/
theorem subgaussian_quantileRK_convergence_of_poly_beta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D β q : ℝ} (h : IsSubgaussianType μ A K D)
    (hβ0 : 0 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hβ_poly : β ≤ (1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4)) *
      q ^ 6 * (1 - q))
    (hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ)) :
    let C' := subgaussianQuantileRKRateCoeff β q K D
    let C_blk := (1 / 2 : ℝ) * C'
    let C_rej := q * C'
    (81 / 512 : ℝ) * q ^ 2 / (24 * D) ^ 2 ≤ C' ∧
      1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real {ω |
        ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
          corruptionRate (A ω) b x_star ≤ β →
          ∀ k : ℕ,
            ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF (A ω) b q x₀ k).toMeasure ≤
              (1 - C_blk / (n : ℝ)) ^ k * ‖x₀ - x_star‖ ^ 2 ∧
            ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF (A ω) b q x₀ k).toMeasure ≤
              (1 - C_rej / (n : ℝ)) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  intro C' C_blk C_rej
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hK1 := h.one_le_K hm hn; have hD6 := h.one_div_six_le_D hm hn
  obtain ⟨hβq, hqβ, hLHS_le, hrate_lb⟩ :=
    subgaussian_quantileRK_poly_beta_sufficient hK1 hD6 hβ0 hq0 hq1 hβ_poly
  have hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) := by
    have hrhs_pos : 0 < (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) := by
      have : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
      exact div_pos (pow_pos (sub_pos.mpr hβq) 3) (mul_pos this (sq_pos_of_pos (by linarith)))
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqm_gt : 288 < q * (m : ℝ) := by
    have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left 1 _)
      (by rw [haddockPropC1_def]; positivity)) hratio
    rw [haddockPropC1_def, mul_one, mul_one_div, div_lt_div_iff₀ (sub_pos.mpr hβq) hn_pos] at h1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hqb_le : (q - β) * (m : ℝ) ≤ q * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    nlinarith
  have hδ : (q - β) ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hβq, by linarith⟩
  have hprob := subgaussian_joint_spectral_bounds_five_exp_prob hm hn hδ h hratio
  refine ⟨hrate_lb, hprob.trans (measureReal_mono fun ω ⟨hMω, hsω⟩ b x_star x₀ hβω k ↦ ?_)⟩
  have hunit := Matrix.hasUnitNormRows_iff.mpr (h.norm_rowLp ω)
  exact ⟨qrk_block_convergence_of_spectral hm hn hunit hβ0 hβω hβq hqβ hcond hqm_gt hsω hMω k,
    qrk_reject_convergence_of_spectral hn hunit hβ0 hβω hβq hqβ hcond hsω hMω k⟩

/-- **Theorem 1.6 (`\label{thm:qrkconv}`, `β`-independent threshold/rate corollary)**: under
`β ≤ (1 / (600 * (1 + 433 K^2)^2 * (24 D)^4)) * q^6 * (1 - q)` and the `β`-independent
aspect-ratio threshold `288 * (4 / (3 * q)) * max 1 (log (4 D K / (3 q))) < m / n`, both
`quantileRKBlockIterPMF` and `quantileRKRejectIterPMF` contract at explicit `(q, D)`-only `O(1/n)`
rates with probability `≥ 1 - 5 * exp(-haddockPropC2 * ((3 / 4) * q) * m)`. -/
theorem subgaussian_quantileRK_convergence_of_poly_beta_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D β q : ℝ} (h : IsSubgaussianType μ A K D)
    (hβ0 : 0 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hβ_poly : β ≤ (1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4)) *
      q ^ 6 * (1 - q))
    (hratio_q : haddockPropC1 * (4 / (3 * q)) * max 1 (Real.log (4 * D * K / (3 * q))) <
      (m : ℝ) / (n : ℝ)) :
    let C_blk := (81 / 1024 : ℝ) * q ^ 2 / (24 * D) ^ 2
    let C_rej := (81 / 512 : ℝ) * q ^ 3 / (24 * D) ^ 2
    0 < C_blk ∧ 0 < C_rej ∧
      1 - 5 * Real.exp (-haddockPropC2 * ((3 / 4 : ℝ) * q) * (m : ℝ)) ≤ μ.real {ω |
        ∀ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n)),
          corruptionRate (A ω) b x_star ≤ β →
          ∀ k : ℕ,
            ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF (A ω) b q x₀ k).toMeasure ≤
              (1 - C_blk / (n : ℝ)) ^ k * ‖x₀ - x_star‖ ^ 2 ∧
            ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF (A ω) b q x₀ k).toMeasure ≤
              (1 - C_rej / (n : ℝ)) ^ k * ‖x₀ - x_star‖ ^ 2} := by
  intro C_blk C_rej
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hK1 := h.one_le_K hm hn; have hD6 := h.one_div_six_le_D hm hn
  have hC_blk_pos : 0 < C_blk := by dsimp only [C_blk]; positivity
  have hC_rej_pos : 0 < C_rej := by dsimp only [C_rej]; positivity
  obtain ⟨_, hqβ, _, _⟩ :=
    subgaussian_quantileRK_poly_beta_sufficient hK1 hD6 hβ0 hq0 hq1 hβ_poly
  have hβ_q4 : β ≤ (1 / 4 : ℝ) * q := by
    have hM1 : (1 : ℝ) ≤ (1 + subgaussianOpNormC * K ^ 2) ^ 2 := by
      have : 1 ≤ 1 + subgaussianOpNormC * K ^ 2 := by
        rw [subgaussianOpNormC_def]; nlinarith [sq_nonneg K]
      nlinarith
    have hD4 : (256 : ℝ) ≤ (24 * D) ^ 4 := by
      have h4 : (4 : ℝ) ≤ 24 * D := by linarith
      have h16 : (16 : ℝ) ≤ (24 * D) ^ 2 := by nlinarith
      nlinarith
    have hcp : 1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4) ≤ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hq51 : q ^ 5 * (1 - q) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hq0.le hq1.le) (sub_le_self 1 hq0.le)
        (sub_nonneg.mpr hq1.le) zero_le_one).trans_eq (mul_one 1)
    calc β ≤ (1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4)) *
            q ^ 6 * (1 - q) := hβ_poly
      _ = (1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4) *
            (q ^ 5 * (1 - q))) * q := by ring
      _ ≤ ((1 / 4 : ℝ) * 1) * q := mul_le_mul_of_nonneg_right
            (mul_le_mul hcp hq51 (mul_nonneg (pow_nonneg hq0.le 5) (sub_nonneg.mpr hq1.le))
              (by norm_num)) hq0.le
      _ = (1 / 4 : ℝ) * q := by ring
  have hqb_ge : (3 / 4 : ℝ) * q ≤ q - β := by linarith
  have hqb_pos : 0 < q - β := lt_of_lt_of_le (by positivity) hqb_ge
  have hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / (n : ℝ) := by
    have hinv : 1 / (q - β) ≤ 4 / (3 * q) := by
      rw [show (4 : ℝ) / (3 * q) = 1 / ((3 / 4 : ℝ) * q) by ring]
      exact one_div_le_one_div_of_le (by positivity) hqb_ge
    have hlog : Real.log (D * K / (q - β)) ≤ Real.log (4 * D * K / (3 * q)) := by
      rw [show 4 * D * K / (3 * q) = D * K / ((3 / 4 : ℝ) * q) by ring]
      exact Real.log_le_log (div_pos (mul_pos h.D_pos h.K_pos) hqb_pos)
        (div_le_div_of_nonneg_left (mul_nonneg h.D_pos.le h.K_pos.le) (by positivity) hqb_ge)
    have hC1 : 0 < haddockPropC1 := by rw [haddockPropC1_def]; positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hinv hC1.le) (max_le_max_left 1 hlog)
      (by positivity) (by positivity)).trans_lt hratio_q
  obtain ⟨hrate_lb, hprob⟩ :=
    subgaussian_quantileRK_convergence_of_poly_beta hn h hβ0 hq0 hq1 hβ_poly hratio
  set C' := subgaussianQuantileRKRateCoeff β q K D
  have hC'_le : C' ≤ 1 := by
    have hM0_pos : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
    have hE_nn : 0 ≤ ((1 + subgaussianOpNormC * K ^ 2) / q) *
        (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) := by
      have h1qb : 0 ≤ 1 - q - β := by linarith
      exact mul_nonneg (div_nonneg hM0_pos.le hq0.le) (add_nonneg (div_nonneg
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (div_nonneg hβ0 h1qb))
    have hqb_le : q - β ≤ q := by linarith
    have hqb4_le : (q - β) ^ 4 ≤ q ^ 2 := by
      have hqb4 : (q - β) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ hqb_pos.le hqb_le 4
      have hq42 : q ^ 4 ≤ q ^ 2 := by
        nlinarith [pow_le_one₀ (n := 2) hq0.le hq1.le, sq_nonneg q]
      exact hqb4.trans hq42
    have hD2 : (16 : ℝ) ≤ (24 * D) ^ 2 := by nlinarith
    have hnum_le : (q - β) ^ 4 / (q ^ 2 * (24 * D) ^ 2) ≤ 1 := by
      rw [div_le_one (mul_pos (sq_pos_of_pos hq0) (by positivity))]
      nlinarith [sq_nonneg q]
    dsimp only [C']; rw [subgaussianQuantileRKRateCoeff_def]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hblk_le : C_blk ≤ (1 / 2 : ℝ) * C' := by
    dsimp only [C_blk]
    rw [show (81 / 1024 : ℝ) * q ^ 2 / (24 * D) ^ 2 =
      (1 / 2 : ℝ) * ((81 / 512 : ℝ) * q ^ 2 / (24 * D) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hrate_lb (by norm_num)
  have hrej_le : C_rej ≤ q * C' := by
    dsimp only [C_rej]
    rw [show (81 / 512 : ℝ) * q ^ 3 / (24 * D) ^ 2 =
      q * ((81 / 512 : ℝ) * q ^ 2 / (24 * D) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hrate_lb hq0.le
  have h1blk_nn : 0 ≤ 1 - ((1 / 2 : ℝ) * C') / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have h1rej_nn : 0 ≤ 1 - (q * C') / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left hC'_le hq0.le).trans (by nlinarith)
  have h1blk_le : 1 - ((1 / 2 : ℝ) * C') / (n : ℝ) ≤ 1 - C_blk / (n : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hblk_le (by positivity)) 1
  have h1rej_le : 1 - (q * C') / (n : ℝ) ≤ 1 - C_rej / (n : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hrej_le (by positivity)) 1
  have hexp_prob : 1 - 5 * Real.exp (-haddockPropC2 * ((3 / 4 : ℝ) * q) * (m : ℝ)) ≤
      1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) := by
    have hC2 : 0 < haddockPropC2 := by rw [haddockPropC2_def]; positivity
    have harg : -haddockPropC2 * (q - β) * (m : ℝ) ≤
        -haddockPropC2 * ((3 / 4 : ℝ) * q) * (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : -haddockPropC2 * (q - β) ≤ -haddockPropC2 * ((3 / 4 : ℝ) * q) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hm_nn
    linarith [Real.exp_le_exp.mpr harg]
  refine ⟨hC_blk_pos, hC_rej_pos, hexp_prob.trans (hprob.trans (measureReal_mono ?_))⟩
  intro ω hω b x_star x₀ hβω k
  obtain ⟨hb, hr⟩ := hω b x_star x₀ hβω k
  exact ⟨hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1blk_nn h1blk_le k) (sq_nonneg _)),
    hr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1rej_nn h1rej_le k) (sq_nonneg _))⟩

/-- **Remark (`arxiv_new.tex:847–848`)**: under identical subgaussian parameters, `QuantileABK`
takes step size `c * n` with dimension-independent rate decrement `r_abk`, while `QuantileRK`
has `O(1 / n)` rate decrement `C_qrk / n` (`r_abk / r_qrk = (r_abk / C_qrk) * n`). -/
theorem quantileABK_vs_quantileRK_subgaussian_rate_comparison {β q K D : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hK1 : 1 ≤ K) (hD6 : (1 / 6 : ℝ) ≤ D) (hβ0 : 0 ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hε : subgaussianEps β q K D < 1)
    (hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2)) :
    let ε := subgaussianEps β q K D
    let r_abk := subgaussianABKRate ε β q K D
    let C_blk := (1 / 2 : ℝ) * subgaussianQuantileRKRateCoeff β q K D
    let C_rej := q * subgaussianQuantileRKRateCoeff β q K D
    let r_blk := C_blk / (n : ℝ)
    let r_rej := C_rej / (n : ℝ)
    0 < subgaussianOptAlpha ε β q K D n ∧ 0 < r_abk ∧ 0 < r_blk ∧ 0 < r_rej ∧
      (n : ℝ) * r_blk = C_blk ∧ (n : ℝ) * r_rej = C_rej ∧
      r_abk / r_blk = (r_abk / C_blk) * (n : ℝ) ∧
      r_abk / r_rej = (r_abk / C_rej) * (n : ℝ) := by
  intro ε r_abk C_blk C_rej r_blk r_rej
  have hq_pos : 0 < q := hβ0.trans_lt hq0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD_pos : 0 < D := by linarith
  have hε_nn : 0 ≤ ε := subgaussianEps_nonneg hq0 hD_pos
  have hqb : 0 < q - β := sub_pos.mpr hq0
  have h4D : 4 ≤ 24 * D := by linarith
  have hden_pos : 0 < (1 + subgaussianOpNormC * K ^ 2) -
      ε * (2 - ε) * ((q - β) ^ 3 / (24 * D) ^ 2) := by
    set s₀ := (q - β) ^ 3 / (24 * D) ^ 2
    set M₀ := 1 + subgaussianOpNormC * K ^ 2
    have h16 : (16 : ℝ) ≤ (24 * D) ^ 2 := by nlinarith
    have hs0_le : s₀ ≤ 1 / 16 :=
      (div_le_div_of_nonneg_left (pow_nonneg hqb.le 3) (by norm_num) h16).trans
        (div_le_div_of_nonneg_right (pow_le_one₀ hqb.le (by linarith)) (by norm_num))
    have hM₀ : (434 : ℝ) ≤ M₀ := by dsimp only [M₀]; rw [subgaussianOpNormC_def]; nlinarith
    have hs0_pos : 0 < s₀ := div_pos (pow_pos hqb 3) (by positivity)
    nlinarith [sq_nonneg (1 - ε), hε]
  have hα_pos : 0 < subgaussianOptAlpha ε β q K D n := by
    rw [subgaussianOptAlpha_def, subgaussianStepCoeff_def]
    exact mul_pos (div_pos (mul_pos hq_pos (sub_pos.mpr hε)) hden_pos) hn_pos
  have hr_abk_pos : 0 < r_abk := by
    dsimp only [r_abk]
    rw [subgaussianABKRate_def, subgaussianABKExactRate_def]
    have hM0_pos : 0 < 1 + subgaussianOpNormC * K ^ 2 := by rw [subgaussianOpNormC_def]; positivity
    have hD24_pos : 0 < 24 * D := by linarith only [h4D]
    exact mul_pos (by norm_num) (div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hε))
      (pow_pos hqb 3)) (mul_pos hM0_pos (sq_pos_of_pos hD24_pos)))
  have hC_qrk_pos : 0 < subgaussianQuantileRKRateCoeff β q K D :=
    (subgaussianQuantileRKRateCoeff_pos_iff hq0 hq_pos).mpr hcond
  have hC_blk_pos : 0 < C_blk := mul_pos (by norm_num) hC_qrk_pos
  have hC_rej_pos : 0 < C_rej := mul_pos hq_pos hC_qrk_pos
  refine ⟨hα_pos, hr_abk_pos, div_pos hC_blk_pos hn_pos, div_pos hC_rej_pos hn_pos,
    mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne', ?_, ?_⟩
  · dsimp only [r_blk]; field_simp [hn_pos.ne', hC_blk_pos.ne']
  · dsimp only [r_rej]; field_simp [hn_pos.ne', hC_rej_pos.ne']

end SubgaussianQRK

/-! ### 2. Erratum Counterexamples for Theorems 1.10 and 1.6 -/

section ErrataCounterexamples

/-- Literal printed formula in `\label{eq:betacondition}` (`arxiv_new.tex:551`). -/
noncomputable def subgaussianPrintedEps (C₃ β q : ℝ) : ℝ :=
  β / (C₃ * (1 - q + β) * (q - β) ^ 6)

/-- **Erratum 1 (`\label{eq:betacondition}`, `arxiv_new.tex:551`)**: (a) for every `K ≥ 1`,
`D ≥ 1/6`, `q ∈ (0, 1)`, and `C₃ = subgaussianC3 K D`, there exists `β > 0` with
`0 ≤ subgaussianPrintedEps C₃ β q < 1` for which the Corollary 1.9 substitution fails; and
(b) with `1 - q + β` in place of `1 - q - β` and `C₃ ≥ 1`, `0 ≤ subgaussianPrintedEps C₃ β q < 1`
holds at `q = 99 / 100, β = 1 / 100 - 1 / 100000` even though Corollary 1.9's condition
fails. -/
theorem not_printed_subgaussianEps_cor_subst :
    (∀ {K D q : ℝ}, 1 ≤ K → (1 / 6 : ℝ) ≤ D → 0 < q → q < 1 →
      ∃ β : ℝ, 0 < β ∧ β < q ∧ q < 1 - β ∧
        0 ≤ subgaussianPrintedEps (subgaussianC3 K D) β q ∧
        subgaussianPrintedEps (subgaussianC3 K D) β q < 1 ∧
        subgaussianPrintedEps (subgaussianC3 K D) β q *
          (((q - β) ^ 3 / (24 * D) ^ 2) / (1 + subgaussianOpNormC * K ^ 2)) <
          Real.sqrt β / Real.sqrt (1 - q - β)) ∧
    (∀ C₃ : ℝ, 1 ≤ C₃ →
      let q : ℝ := 99 / 100; let β : ℝ := 1 / 100 - 1 / 100000
      0 < β ∧ β < q ∧ q < 1 - β ∧
        0 ≤ subgaussianPrintedEps C₃ β q ∧ subgaussianPrintedEps C₃ β q < 1 ∧
        ((q - β) ^ 3 / (24 * (1 / 2 : ℝ)) ^ 2) / (1 + subgaussianOpNormC * (3 : ℝ) ^ 2) <
          Real.sqrt β / Real.sqrt (1 - q - β)) := by
  refine ⟨fun {K D q} hK hD hq0 hq1 ↦ ?_, fun C₃ hC₃ ↦ ?_⟩
  · set M₀ := 1 + subgaussianOpNormC * K ^ 2
    have hM₀ : (434 : ℝ) ≤ M₀ := by dsimp only [M₀]; rw [subgaussianOpNormC_def]; nlinarith
    have h4D : 4 ≤ 24 * D := by linarith
    set W := M₀ * (24 * D) ^ 2
    have hW_pos : 0 < W := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
    set d := min (q / 2) ((1 - q) / 2)
    have hd_pos : 0 < d := lt_min (half_pos hq0) (half_pos (sub_pos.mpr hq1))
    set B := (1 - q) * (q / 2) ^ 6 / (4 * W ^ 2)
    have hB_pos : 0 < B := div_pos (mul_pos (sub_pos.mpr hq1) (pow_pos (half_pos hq0) 6))
      (mul_pos (by norm_num) (sq_pos_of_pos hW_pos))
    set β := min d (min B (1 / 2))
    have hβ_pos : 0 < β := lt_min hd_pos (lt_min hB_pos (by norm_num))
    have hβ_q2 : β ≤ q / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hβ_1q2 : β ≤ (1 - q) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hβq : β < q := hβ_q2.trans_lt (by linarith)
    have hqβ : q < 1 - β := by linarith
    have hqb_ge : q / 2 ≤ q - β := by linarith
    have h1qp_gt : 1 - q < 1 - q + β := by linarith
    have hC₃_eq : subgaussianC3 K D = 1 / W ^ 2 := by
      rw [subgaussianC3_def]; dsimp only [W, M₀]; ring
    have hpe_eq : subgaussianPrintedEps (subgaussianC3 K D) β q =
        β * W ^ 2 / ((1 - q + β) * (q - β) ^ 6) := by
      rw [subgaussianPrintedEps, hC₃_eq]; field_simp [hW_pos.ne']
    have hpe_nn : 0 ≤ subgaussianPrintedEps (subgaussianC3 K D) β q := by
      rw [hpe_eq]; positivity
    have hpe_le_qtr : subgaussianPrintedEps (subgaussianC3 K D) β q ≤ 1 / 4 := by
      have hden_gt : (1 - q) * (q / 2) ^ 6 < (1 - q + β) * (q - β) ^ 6 :=
        calc (1 - q) * (q / 2) ^ 6
            < (1 - q + β) * (q / 2) ^ 6 :=
              mul_lt_mul_of_pos_right h1qp_gt (pow_pos (half_pos hq0) 6)
          _ ≤ (1 - q + β) * (q - β) ^ 6 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hq0).le hqb_ge 6)
                (by linarith)
      have hden_pos : 0 < (1 - q) * (q / 2) ^ 6 :=
        mul_pos (sub_pos.mpr hq1) (pow_pos (half_pos hq0) 6)
      have hβ_le_B : β ≤ B := (min_le_right _ _).trans (min_le_left _ _)
      have hnum : β * W ^ 2 ≤ (1 - q) * (q / 2) ^ 6 / 4 :=
        (mul_le_mul_of_nonneg_right hβ_le_B (sq_nonneg W)).trans_eq
          (by dsimp only [B]; field_simp [hW_pos.ne'])
      rw [hpe_eq]
      exact (div_le_div₀ (by positivity) hnum hden_pos hden_gt.le).trans_eq
        (by field_simp [hden_pos.ne'])
    refine ⟨β, hβ_pos, hβq, hqβ, hpe_nn, hpe_le_qtr.trans_lt (by norm_num), ?_⟩
    have heps_eq : Real.sqrt β / Real.sqrt (1 - q - β) =
        subgaussianEps β q K D * (((q - β) ^ 3 / (24 * D) ^ 2) / M₀) := by
      rw [subgaussianEps_def]
      have hqb_ne : (q - β) ^ 3 ≠ 0 := (pow_pos (sub_pos.mpr hβq) 3).ne'
      have hD_ne : (24 * D) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
      have hM_ne : M₀ ≠ 0 := by linarith
      dsimp only [M₀] at hM_ne ⊢; field_simp [hqb_ne, hD_ne, hM_ne]
    have hpe_lt_eps : subgaussianPrintedEps (subgaussianC3 K D) β q < subgaussianEps β q K D := by
      have heps_pos : 0 < subgaussianEps β q K D := by
        rw [subgaussianEps_def]
        exact mul_pos hW_pos (div_pos (Real.sqrt_pos.mpr hβ_pos)
          (mul_pos (Real.sqrt_pos.mpr (by linarith)) (pow_pos (sub_pos.mpr hβq) 3)))
      have hsq : subgaussianPrintedEps (subgaussianC3 K D) β q ^ 2 <
          subgaussianEps β q K D ^ 2 := by
        rw [subgaussianEps_sq hβ_pos.le hqβ]
        have hpe_pos : 0 < subgaussianPrintedEps (subgaussianC3 K D) β q := by
          rw [hpe_eq]; positivity
        have h1 : (1 - q - β) * (q - β) ^ 6 < (1 - q + β) * (q - β) ^ 6 :=
          mul_lt_mul_of_pos_right (by linarith) (pow_pos (sub_pos.mpr hβq) 6)
        have hlt_pe : subgaussianPrintedEps (subgaussianC3 K D) β q ^ 2 <
            subgaussianPrintedEps (subgaussianC3 K D) β q := by nlinarith
        have hC₃_pos : 0 < subgaussianC3 K D := by
          rw [hC₃_eq]; exact div_pos one_pos (sq_pos_of_pos hW_pos)
        have hpe_le_eps2 : subgaussianPrintedEps (subgaussianC3 K D) β q <
            β / (subgaussianC3 K D * (1 - q - β) * (q - β) ^ 6) := by
          rw [subgaussianPrintedEps]
          refine div_lt_div_of_pos_left hβ_pos
            (mul_pos (mul_pos hC₃_pos (by linarith)) (pow_pos (sub_pos.mpr hβq) 6)) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_lt_mul_of_pos_left h1 hC₃_pos
        exact hlt_pe.trans hpe_le_eps2
      exact (sq_lt_sq₀ hpe_nn heps_pos.le).mp hsq
    rw [heps_eq]
    exact mul_lt_mul_of_pos_right hpe_lt_eps (div_pos (div_pos (pow_pos (sub_pos.mpr hβq) 3)
      (by positivity)) (by linarith))
  · intro q β
    have hnum_nn : (0 : ℝ) ≤ β := by dsimp only [β]; norm_num
    have hden_pos : 0 < (1 - q + β) * (q - β) ^ 6 := by dsimp only [q, β]; norm_num
    have hpe_le : subgaussianPrintedEps C₃ β q ≤ β / ((1 - q + β) * (q - β) ^ 6) := by
      rw [subgaussianPrintedEps]
      refine div_le_div_of_nonneg_left hnum_nn hden_pos ?_
      nlinarith only [hC₃, hden_pos]
    have hpe_lt1 : subgaussianPrintedEps C₃ β q < 1 :=
      hpe_le.trans_lt (by dsimp only [q, β]; norm_num)
    have hcond_fail : ((q - β) ^ 3 / (24 * (1 / 2 : ℝ)) ^ 2) /
        (1 + subgaussianOpNormC * (3 : ℝ) ^ 2) < Real.sqrt β / Real.sqrt (1 - q - β) := by
      rw [subgaussianOpNormC_def]
      have h1 : (1 : ℝ) < Real.sqrt β / Real.sqrt (1 - q - β) := by
        rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num [q, β]))]
        exact Real.sqrt_lt_sqrt (by norm_num [q, β]) (by norm_num [q, β])
      have h2 : ((q - β) ^ 3 / (24 * (1 / 2 : ℝ)) ^ 2) /
          (1 + (433 : ℝ) * (3 : ℝ) ^ 2) < 1 := by norm_num [q, β]
      linarith
    refine ⟨by norm_num [β], by norm_num [q, β], by norm_num [q, β],
      by rw [subgaussianPrintedEps]; positivity, hpe_lt1, hcond_fail⟩

/-- **Erratum 2 (`\label{thm:qrkconv}`, `arxiv_new.tex:481`)**: omitting the exponent `^k`
from `(1 - C_q / n)` fails at `k = 0` for every non-exact start `x₀ ≠ x_star` and `C_q > 0`. -/
theorem not_qrkconv_without_pow_k {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n))
    (hne : x₀ ≠ x_star) {q C_q : ℝ} (hC : 0 < C_q) :
    ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ 0).toMeasure ≤
        (1 - C_q / (n : ℝ)) * ‖x₀ - x_star‖ ^ 2) ∧
    ¬ (∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ 0).toMeasure ≤
        (1 - C_q / (n : ℝ)) * ‖x₀ - x_star‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he0_pos : 0 < ‖x₀ - x_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt : (1 - C_q / (n : ℝ)) * ‖x₀ - x_star‖ ^ 2 < ‖x₀ - x_star‖ ^ 2 := by
    have : 1 - C_q / (n : ℝ) < 1 := by linarith [div_pos hC hn_pos]
    nlinarith
  rw [quantileRKBlockIterPMF_zero, quantileRKRejectIterPMF_zero, PMF.toMeasure_pure,
    integral_dirac _ x₀]
  exact ⟨hlt.not_ge, hlt.not_ge⟩

end ErrataCounterexamples

/-! ### 3. Joint Intended-Domain Witness (`uniformSphereRandomMatrix3`) -/

section JointWitness

/-- **Joint intended-domain witness**: on `uniformSphereRandomMatrix3 (10 ^ 18)` (`n = 3`,
`K = 3`, `D = 1 / 2`) with `q = 1 / 2` and nonzero corruption `β = 1 / 10^18`, all spectral and
step-size hypotheses of `quantileABK_subgaussian_convergence`,
`subgaussian_quantileRK_block_convergence`, and `subgaussian_quantileRK_reject_convergence` hold
jointly with probability `> 1 / 2`, yielding a non-degenerate corrupted system where all three
convergence guarantees hold simultaneously. -/
theorem subgaussian_convergence_joint_witness :
    let m : ℕ := 10 ^ 18
    let q : ℝ := 1 / 2
    let β : ℝ := 1 / (m : ℝ)
    let K : ℝ := 3
    let D : ℝ := 1 / 2
    let ε := subgaussianEps β q K D
    let α := subgaussianOptAlpha ε β q K D 3
    let C_abk := subgaussianABKRate ε β q K D
    let C_blk := (1 / 2 : ℝ) * subgaussianQuantileRKRateCoeff β q K D
    let C_rej := q * subgaussianQuantileRKRateCoeff β q K D
    ∃ ω : uniformSphereSampleSpace3 m,
      let A := uniformSphereRandomMatrix3 m ω
      let x_star : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
      let x₀ : EuclideanSpace ℝ (Fin 3) := 0
      let b : Fin m → ℝ := fun i ↦
        if i = 0 then ⟪A.rowLp i, x_star⟫_ℝ + 100 else ⟪A.rowLp i, x_star⟫_ℝ
      A.HasUnitNormRows ∧ x_star ≠ 0 ∧ x₀ ≠ x_star ∧ 0 < β ∧ corruptionRate A b x_star = β ∧
        0 < C_abk ∧ C_abk ≤ 1 ∧ 0 < C_blk ∧ 0 < C_rej ∧
        (∀ k : ℕ, ‖quantileABKIter A b q α x₀ k - x_star‖ ^ 2 ≤
          (1 - C_abk) ^ k * ‖x₀ - x_star‖ ^ 2) ∧
        (∀ k : ℕ, ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ k).toMeasure ≤
          (1 - C_blk / 3) ^ k * ‖x₀ - x_star‖ ^ 2) ∧
        (∀ k : ℕ, ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ k).toMeasure ≤
          (1 - C_rej / 3) ^ k * ‖x₀ - x_star‖ ^ 2) := by
  intro m q β K D ε α C_abk C_blk C_rej
  have hm : 1 ≤ m := by dsimp only [m]; norm_num
  have hn : 1 ≤ (3 : ℕ) := by norm_num
  have hsubg := isSubgaussianType_uniformSphereRandomMatrix3 m
  have hβ0 : 0 ≤ β := by dsimp only [β, m]; positivity
  have hβ_pos : 0 < β := by dsimp only [β, m]; positivity
  have hq0 : β < q := by norm_num [β, q, m]
  have hqβ : q < 1 - β := by norm_num [β, q, m]
  have hβ_poly : β ≤ (1 / (600 * (1 + subgaussianOpNormC * K ^ 2) ^ 2 * (24 * D) ^ 4)) *
      q ^ 6 * (1 - q) := by
    rw [subgaussianOpNormC_def]; norm_num [β, q, K, D, m]
  have hε_lt : ε < 1 := by
    refine (subgaussianEps_lt_one_iff hβ0 hq0 hqβ (by norm_num [D])).mpr ?_
    rw [subgaussianC3_def, subgaussianOpNormC_def]
    norm_num [β, q, K, D, m]
  have hlog_le : Real.log (D * K / (q - β)) ≤ 2 := by
    have hlt : D * K / (q - β) < Real.exp 2 := by
      have he2 : (7 : ℝ) < Real.exp 2 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
      have harg : D * K / (q - β) < 7 := by norm_num [D, K, q, β, m]
      linarith
    exact (Real.log_le_log (by norm_num [D, K, q, β, m]) hlt.le).trans_eq (Real.log_exp 2)
  have hratio : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) <
      (m : ℝ) / ((3 : ℕ) : ℝ) := by
    have hmax : max 1 (Real.log (D * K / (q - β))) ≤ 2 := max_le (by norm_num) hlog_le
    have h1 : haddockPropC1 * (1 / (q - β)) * max 1 (Real.log (D * K / (q - β))) ≤
        288 * (1 / (q - β)) * 2 := by
      rw [haddockPropC1_def]
      exact mul_le_mul_of_nonneg_left hmax (by positivity)
    have h2 : 288 * (1 / (q - β)) * 2 < (m : ℝ) / ((3 : ℕ) : ℝ) := by norm_num [q, β, m]
    linarith
  have hK1 : 1 ≤ K := by norm_num [K]
  have hD6 : (1 / 6 : ℝ) ≤ D := by norm_num [D]
  obtain ⟨_, _, hLHS_le, hrate_lb⟩ :=
    subgaussian_quantileRK_poly_beta_sufficient hK1 hD6 hβ0 (by norm_num [q]) (by norm_num [q])
      hβ_poly
  have hcond : (q / (q - β)) * (2 * Real.sqrt β / Real.sqrt (1 - q - β) + β / (1 - q - β)) <
      (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) := by
    have hrhs_pos : 0 < (q - β) ^ 3 / ((1 + subgaussianOpNormC * K ^ 2) * (24 * D) ^ 2) := by
      rw [subgaussianOpNormC_def]; norm_num [q, β, K, D, m]
    linarith
  obtain ⟨hC_abk_pos, hC_abk_le, _⟩ :=
    quantileABK_subgaussian_convergence hm hn hsubg hβ0 hq0 hqβ hε_lt hratio
  have hC_blk_pos : 0 < C_blk := by
    have : 0 < subgaussianQuantileRKRateCoeff β q K D :=
      lt_of_lt_of_le (by norm_num [q, D]) hrate_lb
    exact mul_pos (by norm_num) this
  have hC_rej_pos : 0 < C_rej := by
    have : 0 < subgaussianQuantileRKRateCoeff β q K D :=
      lt_of_lt_of_le (by norm_num [q, D]) hrate_lb
    exact mul_pos (by norm_num [q]) this
  have hδ : (q - β) ∈ Set.Ioc 0 1 := ⟨sub_pos.mpr hq0, by linarith⟩
  set GoodSpec : Set (uniformSphereSampleSpace3 m) := {ω |
    ‖uniformSphereRandomMatrix3 m ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / 3) ∧
      ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / 3) ≤
        restrictedMinSingularValueSq (uniformSphereRandomMatrix3 m ω) (q - β)}
  have hprob_gt : (1 / 2 : ℝ) < (uniformSphereProductMeasure3 m).real GoodSpec := by
    have hprob1 : 1 - 5 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤
        (uniformSphereProductMeasure3 m).real GoodSpec := by
      have hj := subgaussian_joint_spectral_bounds_five_exp_prob hm hn hδ hsubg hratio
      simpa only [GoodSpec, K, D, Nat.cast_ofNat] using hj
    have harg : (3 : ℝ) < haddockPropC2 * (q - β) * (m : ℝ) := by
      rw [haddockPropC2_def]; norm_num [q, β, m]
    have he3 : (19 : ℝ) < Real.exp 3 := by
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ h27 (by norm_num) (by decide)
      linarith [show (19 : ℝ) < (27 / 10) ^ 3 by norm_num]
    have hexp_lt : Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) < Real.exp (-3) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg] at hexp_lt
    have hinv : Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) < 1 / 19 :=
      hexp_lt.trans (inv_lt_of_inv_lt₀ (by norm_num) (by linarith))
    exact (show (1 / 2 : ℝ) < 1 - 5 * (1 / 19 : ℝ) by norm_num).trans
      ((sub_lt_sub_left (mul_lt_mul_of_pos_left hinv (by norm_num)) 1).trans_le hprob1)
  have hGood_ne : GoodSpec.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty] at hprob_gt
    linarith
  obtain ⟨ω, hMω, hsω⟩ := hGood_ne
  refine ⟨ω, ?_⟩
  intro A x_star x₀ b
  have hunit : A.HasUnitNormRows := hasUnitNormRows_uniformSphereRandomMatrix3 m ω
  have hx_ne : x_star ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) h0
    simp [x_star] at h1
  have hcorr_set : corruptedRows A b x_star = {0} := by
    ext i; rw [mem_corruptedRows_iff, Finset.mem_singleton]
    rcases eq_or_ne i 0 with rfl | hne
    · simp [b]
    · simp [b, hne]
  have hcorr : corruptionRate A b x_star = β := by
    rw [corruptionRate_def, hcorr_set, Finset.card_singleton, Fintype.card_fin, Nat.cast_one]
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hseq := isQuantileABKSeq_quantileABKIter A b (q := q)
    ⟨by dsimp only [q]; norm_num, by dsimp only [q]; norm_num⟩ α x₀
  have hm_gt : 288 * (Fintype.card (Fin 3) : ℝ) < (q - β) * (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin, Fintype.card_fin]; norm_num [q, β, m]
  have hqm_gt : 288 < q * (m : ℝ) := by norm_num [q, m]
  refine ⟨hunit, hx_ne, hx_ne.symm, hβ_pos, hcorr, hC_abk_pos, hC_abk_le, hC_blk_pos,
    hC_rej_pos,
    fun k ↦ (quantileABK_subgaussian_of_spectral_bounds A b x_star x₀ hcorr.le hq0 hqβ hK1 hD6
      ⟨subgaussianEps_nonneg hq0 (by norm_num [D]), hε_lt⟩ le_rfl hm_gt
      (by simpa only [Fintype.card_fin, K, D, Nat.cast_ofNat] using hsω)
      (by simpa only [Fintype.card_fin, K, D, Nat.cast_ofNat] using hMω)
      (by simpa only [Fintype.card_fin] using hseq) k).1,
    fun k ↦ by
      simpa only [Nat.cast_ofNat] using
        qrk_block_convergence_of_spectral hm hn hunit hβ0 hcorr.le hq0 hqβ hcond hqm_gt
          hsω hMω k,
    fun k ↦ by
      simpa only [Nat.cast_ofNat] using
        qrk_reject_convergence_of_spectral hn hunit hβ0 hcorr.le hq0 hqβ hcond hsω hMω k⟩

end JointWitness

end Papers.arxiv_2206_12554

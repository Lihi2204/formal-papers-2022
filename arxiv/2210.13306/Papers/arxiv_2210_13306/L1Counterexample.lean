module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "Locally almost square
   Banach lattices", arXiv:2210.13306, https://arxiv.org/abs/2210.13306. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13306.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Non-Reversibility Witness: `L₁([0, 1])` is Weakly Almost Square and `D2P`

This module formalizes the separating counterexample in Section 3 of Stefano Ciaci,
*"Locally almost square Banach lattices"* (`arXiv:2210.13306`), showing that the implication
`positive LASQ → D2P` does not reverse even for Banach lattices:

- `isWASQ_L1_Icc`: `L₁([0, 1])` is weakly almost square (`NormedSpace.IsWASQ`), proved via
  Rademacher perturbations `x_n = r_n ⋅ y`, dyadic step-function approximation, and Bessel's
  inequality in `L₂([0, 1])`.
- `hasD2P_L1_Icc`: `L₁([0, 1])` has the diameter two property (`NormedSpace.HasD2P`), even
  though `not_isPositiveLASQ_L1_Icc` (in `Papers/arxiv_2210_13306/Defs.lean`) shows it is not
  `positive LASQ`.

## Main declarations

- `Papers.arxiv_2210_13306.isWASQ_L1_Icc`
- `Papers.arxiv_2210_13306.hasD2P_L1_Icc`

## Source correspondence

- `main.tex:212`: `isWASQ_L1_Icc`, `hasD2P_L1_Icc`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2210_13306

/-! ### Converse Witness: `L₁([0, 1])` is `WASQ` and `D2P` (but not `positive LASQ`) -/

section L1IccWitness

private def rademacher (n : ℕ) (t : ℝ) : ℝ :=
  if Int.floor ((2 : ℝ) ^ n * t) % 2 = 0 then 1 else -1

private def dyadicIco (N k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ N) (((k : ℝ) + 1) / (2 : ℝ) ^ N)

private lemma measurable_rademacher (n : ℕ) : Measurable (rademacher n) := by
  have hfl : Measurable (fun t : ℝ ↦ Int.floor ((2 : ℝ) ^ n * t) % 2) :=
    (measurable_from_top (f := fun k : ℤ ↦ k % 2)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  exact Measurable.ite (hfl (measurableSet_singleton 0)) measurable_const measurable_const

private lemma abs_rademacher (n : ℕ) (t : ℝ) : |rademacher n t| = 1 := by
  dsimp [rademacher]; split_ifs <;> norm_num

private lemma rademacher_eq_one_or_neg_one (n : ℕ) (t : ℝ) :
    rademacher n t = 1 ∨ rademacher n t = -1 := by
  dsimp [rademacher]; split_ifs <;> simp

private lemma dyadicIco_split (N k : ℕ) :
    dyadicIco (N + 1) (2 * k) ∪ dyadicIco (N + 1) (2 * k + 1) = dyadicIco N k := by
  have h1 : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = (k : ℝ) / (2 : ℝ) ^ N := by
    push_cast; rw [pow_succ]; field_simp
  have h2 : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) = ((k : ℝ) + 1) / (2 : ℝ) ^ N := by
    push_cast; rw [pow_succ]; field_simp; ring
  have h3 : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) =
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by push_cast; ring
  have hle1 : (k : ℝ) / (2 : ℝ) ^ N ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by
    rw [← h1]; gcongr; exact_mod_cast (by omega : 2 * k ≤ 2 * k + 1)
  have hle2 : ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ N := by
    rw [← h2]; gcongr; exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 1 + 1)
  dsimp [dyadicIco]
  rw [h1, h2, h3, Set.Ico_union_Ico_eq_Ico hle1 hle2]

private lemma dyadicIco_split_disjoint (N k : ℕ) :
    Disjoint (dyadicIco (N + 1) (2 * k)) (dyadicIco (N + 1) (2 * k + 1)) := by
  refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
  have h1 : t < (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) := ht1.2
  have h2 : ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) ≤ t := ht2.1
  have heq : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) =
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by push_cast; ring
  linarith

private lemma rademacher_eq_one_of_mem_even {M k : ℕ} {t : ℝ} (ht : t ∈ dyadicIco M (2 * k)) :
    rademacher M t = 1 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hlo : ((2 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ M * t := by
    have h := (div_le_iff₀ hpow).mp ht.1; linarith
  have hhi : (2 : ℝ) ^ M * t < ((2 * k : ℕ) : ℝ) + 1 := by
    have h := (lt_div_iff₀ hpow).mp ht.2; linarith
  have hfl : Int.floor ((2 : ℝ) ^ M * t) = ((2 * k : ℕ) : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  dsimp [rademacher]
  rw [hfl]
  have hmod : (((2 * k : ℕ) : ℤ)) % 2 = 0 := by omega
  rw [hmod]
  simp

private lemma rademacher_eq_neg_one_of_mem_odd {M k : ℕ} {t : ℝ}
    (ht : t ∈ dyadicIco M (2 * k + 1)) : rademacher M t = -1 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hlo : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ M * t := by
    have h := (div_le_iff₀ hpow).mp ht.1; linarith
  have hhi : (2 : ℝ) ^ M * t < ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    have h := (lt_div_iff₀ hpow).mp ht.2; linarith
  have hfl : Int.floor ((2 : ℝ) ^ M * t) = ((2 * k + 1 : ℕ) : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  dsimp [rademacher]
  rw [hfl]
  have hmod : (((2 * k + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
  exact ite_eq_right_iff.mpr fun h ↦ (hmod h).elim

private lemma volume_dyadicIco (N k : ℕ) :
    MeasureTheory.volume (dyadicIco N k) = ENNReal.ofReal ((2 : ℝ) ^ N)⁻¹ := by
  dsimp [dyadicIco]
  rw [Real.volume_Ico]
  congr 1
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  field_simp
  ring

private lemma isFiniteMeasure_volume_dyadicIco (M k : ℕ) :
    IsFiniteMeasure (MeasureTheory.volume.restrict (dyadicIco M k)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_dyadicIco]; exact ENNReal.ofReal_lt_top⟩

private lemma integrableOn_rademacher_dyadicIco (n M k : ℕ) :
    IntegrableOn (rademacher n) (dyadicIco M k) MeasureTheory.volume := by
  have := isFiniteMeasure_volume_dyadicIco M k
  refine Integrable.of_bound (measurable_rademacher n).aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_rademacher]

private lemma integrableOn_rademacher_mul_dyadicIco (n₁ n₂ M k : ℕ) :
    IntegrableOn (fun t ↦ rademacher n₁ t * rademacher n₂ t) (dyadicIco M k)
      MeasureTheory.volume := by
  have := isFiniteMeasure_volume_dyadicIco M k
  refine Integrable.of_bound
    ((measurable_rademacher n₁).mul (measurable_rademacher n₂)).aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_rademacher, abs_rademacher, mul_one]

private lemma setIntegral_rademacher_dyadicIco_volume_eq_zero :
    ∀ d M k : ℕ, ∫ t in dyadicIco M k, rademacher (M + 1 + d) t ∂MeasureTheory.volume = 0
  | 0, M, k => by
    rw [← dyadicIco_split M k,
      MeasureTheory.setIntegral_union (dyadicIco_split_disjoint M k) measurableSet_Ico
        (integrableOn_rademacher_dyadicIco _ _ _) (integrableOn_rademacher_dyadicIco _ _ _)]
    have hL : ∫ t in dyadicIco (M + 1) (2 * k), rademacher (M + 1) t ∂MeasureTheory.volume =
        (2 : ℝ)⁻¹ ^ (M + 1) := by
      have hm : MeasurableSet (dyadicIco (M + 1) (2 * k)) := measurableSet_Ico
      rw [MeasureTheory.setIntegral_congr_fun hm
          (fun t ht ↦ rademacher_eq_one_of_mem_even ht),
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def, volume_dyadicIco,
        ENNReal.toReal_ofReal (by positivity), inv_pow]
    have hR : ∫ t in dyadicIco (M + 1) (2 * k + 1), rademacher (M + 1) t ∂MeasureTheory.volume =
        -((2 : ℝ)⁻¹ ^ (M + 1)) := by
      have hm : MeasurableSet (dyadicIco (M + 1) (2 * k + 1)) := measurableSet_Ico
      rw [MeasureTheory.setIntegral_congr_fun hm
          (fun t ht ↦ rademacher_eq_neg_one_of_mem_odd ht),
        MeasureTheory.setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, volume_dyadicIco,
        ENNReal.toReal_ofReal (by positivity), inv_pow, mul_neg_one]
    simp only [Nat.add_zero]
    rw [hL, hR, add_neg_cancel]
  | d + 1, M, k => by
    rw [← dyadicIco_split M k,
      MeasureTheory.setIntegral_union (dyadicIco_split_disjoint M k) measurableSet_Ico
        (integrableOn_rademacher_dyadicIco _ _ _) (integrableOn_rademacher_dyadicIco _ _ _)]
    have heq : M + 1 + (d + 1) = (M + 1) + 1 + d := by omega
    rw [heq, setIntegral_rademacher_dyadicIco_volume_eq_zero d (M + 1) (2 * k),
      setIntegral_rademacher_dyadicIco_volume_eq_zero d (M + 1) (2 * k + 1), add_zero]

private lemma setIntegral_rademacher_mul_dyadicIco_volume_eq_zero :
    ∀ d₁ N k n₂ : ℕ, N + 1 + d₁ < n₂ →
      ∫ t in dyadicIco N k, rademacher (N + 1 + d₁) t * rademacher n₂ t
        ∂MeasureTheory.volume = 0
  | 0, N, k, n₂, hn₂ => by
    rw [← dyadicIco_split N k,
      MeasureTheory.setIntegral_union (dyadicIco_split_disjoint N k) measurableSet_Ico
        (integrableOn_rademacher_mul_dyadicIco _ _ _ _)
        (integrableOn_rademacher_mul_dyadicIco _ _ _ _)]
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n₂ = (N + 1) + 1 + d := ⟨n₂ - (N + 2), by omega⟩
    have hL : ∫ t in dyadicIco (N + 1) (2 * k),
          rademacher (N + 1) t * rademacher (N + 1 + 1 + d) t ∂MeasureTheory.volume = 0 := by
      have hm : MeasurableSet (dyadicIco (N + 1) (2 * k)) := measurableSet_Ico
      rw [MeasureTheory.setIntegral_congr_fun hm
          (fun t ht ↦ by rw [rademacher_eq_one_of_mem_even ht, one_mul])]
      exact setIntegral_rademacher_dyadicIco_volume_eq_zero d (N + 1) (2 * k)
    have hR : ∫ t in dyadicIco (N + 1) (2 * k + 1),
          rademacher (N + 1) t * rademacher (N + 1 + 1 + d) t ∂MeasureTheory.volume = 0 := by
      have hm : MeasurableSet (dyadicIco (N + 1) (2 * k + 1)) := measurableSet_Ico
      rw [MeasureTheory.setIntegral_congr_fun hm
          (fun t ht ↦ by rw [rademacher_eq_neg_one_of_mem_odd ht, neg_one_mul])]
      rw [integral_neg, setIntegral_rademacher_dyadicIco_volume_eq_zero d (N + 1) (2 * k + 1),
        neg_zero]
    simp only [Nat.add_zero] at hL hR ⊢
    rw [hL, hR, add_zero]
  | d₁ + 1, N, k, n₂, hn₂ => by
    rw [← dyadicIco_split N k,
      MeasureTheory.setIntegral_union (dyadicIco_split_disjoint N k) measurableSet_Ico
        (integrableOn_rademacher_mul_dyadicIco _ _ _ _)
        (integrableOn_rademacher_mul_dyadicIco _ _ _ _)]
    have heq : N + 1 + (d₁ + 1) = (N + 1) + 1 + d₁ := by omega
    rw [heq, setIntegral_rademacher_mul_dyadicIco_volume_eq_zero d₁ (N + 1) (2 * k) n₂
        (by omega),
      setIntegral_rademacher_mul_dyadicIco_volume_eq_zero d₁ (N + 1) (2 * k + 1) n₂ (by omega),
      add_zero]

private lemma dyadicIco_subset_Icc {N k : ℕ} (hk : k < 2 ^ N) :
    dyadicIco N k ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hpow.le) ht.1, ?_⟩
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast hk
  exact ht.2.le.trans ((div_le_one hpow).mpr hk1)

private lemma setIntegral_rademacher_dyadicIco_eq_zero {N n k : ℕ} (hn : N < n) (hk : k < 2 ^ N) :
    ∫ t in dyadicIco N k, rademacher n t
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 := by
  have hm : MeasurableSet (dyadicIco N k) := measurableSet_Ico
  rw [Measure.restrict_restrict hm, Set.inter_eq_left.mpr (dyadicIco_subset_Icc hk)]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = N + 1 + d := ⟨n - (N + 1), by omega⟩
  exact setIntegral_rademacher_dyadicIco_volume_eq_zero d N k

private lemma setIntegral_rademacher_mul_dyadicIco_eq_zero {N n₁ n₂ k : ℕ} (hn₁ : N < n₁)
    (hn₁₂ : n₁ < n₂) (hk : k < 2 ^ N) :
    ∫ t in dyadicIco N k, rademacher n₁ t * rademacher n₂ t
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 := by
  have hm : MeasurableSet (dyadicIco N k) := measurableSet_Ico
  rw [Measure.restrict_restrict hm, Set.inter_eq_left.mpr (dyadicIco_subset_Icc hk)]
  obtain ⟨d₁, rfl⟩ : ∃ d₁ : ℕ, n₁ = N + 1 + d₁ := ⟨n₁ - (N + 1), by omega⟩
  exact setIntegral_rademacher_mul_dyadicIco_volume_eq_zero d₁ N k n₂ hn₁₂

private lemma nat_floor_eq_of_mem_dyadicIco {N j : ℕ} {t : ℝ} (ht : t ∈ dyadicIco N j) :
    Nat.floor ((2 : ℝ) ^ N * t) = j := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have ht0 : 0 ≤ (2 : ℝ) ^ N * t :=
    mul_nonneg hpow.le (le_trans (div_nonneg (Nat.cast_nonneg j) hpow.le) ht.1)
  have hlo : (j : ℝ) ≤ (2 : ℝ) ^ N * t := by
    have h := (div_le_iff₀ hpow).mp ht.1; linarith
  have hhi : (2 : ℝ) ^ N * t < (j : ℝ) + 1 := by
    have h := (lt_div_iff₀ hpow).mp ht.2; linarith
  exact (Nat.floor_eq_iff ht0).mpr ⟨hlo, hhi⟩

private lemma exists_dyadic_step_integral_sub_le {g : ℝ → ℝ}
    (hg : Integrable g (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin (2 ^ N) → ℝ),
      ∫ t, |g t - ∑ k : Fin (2 ^ N), c k * (dyadicIco N k).indicator (fun _ ↦ 1) t|
        ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ ε := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_val : μ Set.univ = 1 := by simp [μ]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_val]; exact ENNReal.one_lt_top⟩
  obtain ⟨h, -, hh_int_sub, hh_cont, hh_int⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 2)
  have h_unif := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous
    hh_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at h_unif
  obtain ⟨δ, hδ, hδ_unif⟩ := h_unif (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have h2N : (1 : ℝ) / (2 : ℝ) ^ N < δ := by
    have hlt : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hinv : (1 : ℝ) / (2 : ℝ) ^ N ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hlt
    exact hinv.trans_lt (by simpa [one_div] using hN)
  let c : Fin (2 ^ N) → ℝ := fun k ↦ h ((k : ℝ) / (2 : ℝ) ^ N)
  let s : ℝ → ℝ := fun t ↦
    ∑ k : Fin (2 ^ N), c k * (dyadicIco N k).indicator (fun _ ↦ 1) t
  have hs_meas : Measurable s := Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ico)
  have hs_bdd : ∀ t : ℝ, ‖s t‖ ≤ ∑ k : Fin (2 ^ N), |c k| := fun t ↦ by
    rw [Real.norm_eq_abs]
    calc |s t| ≤ ∑ k : Fin (2 ^ N), |c k * (dyadicIco N k).indicator (fun _ ↦ 1) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 ^ N), |c k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          by_cases ht : t ∈ dyadicIco N k
          · simp [ht]
          · simp [ht, abs_nonneg]
  have hs_int : Integrable s μ := Integrable.of_bound hs_meas.aestronglyMeasurable _
    (Filter.Eventually.of_forall hs_bdd)
  have hae_Ico : ∀ᵐ t ∂μ, t ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ t ∈ Set.Ico (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
      rintro t ⟨ht_not, ht0, ht1⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact ht_not ⟨ht0, lt_of_le_of_ne ht1 hne⟩
    have hzero : μ {t : ℝ | ¬ t ∈ Set.Ico (0 : ℝ) 1} ≤ 0 := by
      calc μ {t : ℝ | ¬ t ∈ Set.Ico (0 : ℝ) 1}
          = MeasureTheory.volume ({t : ℝ | ¬ t ∈ Set.Ico (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1) := by
            rw [Measure.restrict_apply' measurableSet_Icc]
        _ ≤ MeasureTheory.volume {(1 : ℝ)} := measure_mono hsub
        _ = 0 := MeasureTheory.measure_singleton (1 : ℝ)
    exact le_antisymm hzero bot_le
  have hhs_ae : ∀ᵐ t ∂μ, |h t - s t| ≤ ε / 2 := by
    filter_upwards [hae_Ico] with t ht
    have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    let k₀ : ℕ := Nat.floor ((2 : ℝ) ^ N * t)
    have hk₀_lt : k₀ < 2 ^ N := (Nat.floor_lt (mul_nonneg hpow.le ht.1)).mpr <| by
      calc (2 : ℝ) ^ N * t < (2 : ℝ) ^ N * 1 := mul_lt_mul_of_pos_left ht.2 hpow
        _ = ((2 ^ N : ℕ) : ℝ) := by norm_cast; ring
    let kFin : Fin (2 ^ N) := ⟨k₀, hk₀_lt⟩
    have ht_mem : t ∈ dyadicIco N k₀ := by
      refine ⟨(div_le_iff₀ hpow).mpr ?_, (lt_div_iff₀ hpow).mpr ?_⟩
      · exact (Nat.floor_le (mul_nonneg hpow.le ht.1)).trans (by rw [mul_comm])
      · rw [mul_comm]; exact Nat.lt_floor_add_one _
    have hs_eq : s t = c kFin := by
      dsimp [s]
      rw [Finset.sum_eq_single kFin]
      · simp [kFin, ht_mem]
      · intro j _ hj
        have hnot : t ∉ dyadicIco N j := fun htj ↦
          hj (Fin.ext (nat_floor_eq_of_mem_dyadicIco htj).symm)
        simp [hnot]
      · intro hmem; exact (hmem (Finset.mem_univ kFin)).elim
    have hk_mem_Icc : (k₀ : ℝ) / (2 : ℝ) ^ N ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg k₀) hpow.le, (div_le_one hpow).mpr ?_⟩
      exact_mod_cast hk₀_lt.le
    have ht_mem_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hdist : dist t ((k₀ : ℝ) / (2 : ℝ) ^ N) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_mem.1)]
      have hsub : t - (k₀ : ℝ) / (2 : ℝ) ^ N < 1 / (2 : ℝ) ^ N := by
        have h1 : t < ((k₀ : ℝ) + 1) / (2 : ℝ) ^ N := ht_mem.2
        linarith [show ((k₀ : ℝ) + 1) / (2 : ℝ) ^ N - (k₀ : ℝ) / (2 : ℝ) ^ N =
          1 / (2 : ℝ) ^ N by ring]
      exact hsub.trans h2N
    rw [hs_eq]
    simpa [c, kFin, Real.dist_eq] using (hδ_unif t ht_mem_Icc _ hk_mem_Icc hdist).le
  have hhs_int : ∫ t, |h t - s t| ∂μ ≤ ε / 2 := by
    have hle := integral_mono_ae (hh_int.sub hs_int).abs (integrable_const (ε / 2)) hhs_ae
    simpa [μ, hμ_val] using hle
  have htri : ∫ t, |g t - s t| ∂μ ≤ (∫ t, |g t - h t| ∂μ) + (∫ t, |h t - s t| ∂μ) := by
    have hle : ∀ t, |g t - s t| ≤ |g t - h t| + |h t - s t| := fun t ↦ by
      calc |g t - s t| = |(g t - h t) + (h t - s t)| := by ring_nf
        _ ≤ |g t - h t| + |h t - s t| := abs_add_le _ _
    have h_int_lhs : Integrable (fun t ↦ |g t - s t|) μ := (hg.sub hs_int).abs
    have h_int_rhs : Integrable (fun t ↦ |g t - h t| + |h t - s t|) μ :=
      (hg.sub hh_int).abs.add (hh_int.sub hs_int).abs
    exact (integral_mono h_int_lhs h_int_rhs hle).trans_eq
      (integral_add (hg.sub hh_int).abs (hh_int.sub hs_int).abs)
  refine ⟨N, c, htri.trans ?_⟩
  have hgh' : ∫ t, |g t - h t| ∂μ ≤ ε / 2 := by simpa only [Real.norm_eq_abs] using hh_int_sub
  linarith

private lemma rademacher_integral_tendsto_zero (g : ℝ → ℝ)
    (hg : Integrable g (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Tendsto (fun n : ℕ ↦ ∫ t, rademacher n t * g t
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_val : μ Set.univ = 1 := by simp [μ]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_val]; exact ENNReal.one_lt_top⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, c, hstep⟩ := exists_dyadic_step_integral_sub_le hg (by positivity : 0 < ε / 2)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  let s : ℝ → ℝ := fun t ↦
    ∑ k : Fin (2 ^ N), c k * (dyadicIco N k).indicator (fun _ ↦ 1) t
  have hs_meas : Measurable s := Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ico)
  have hrs_zero : ∫ t, rademacher n t * s t ∂μ = 0 := by
    have hterm_int : ∀ k ∈ (Finset.univ : Finset (Fin (2 ^ N))),
        Integrable (fun t ↦ c k * (dyadicIco N k).indicator (rademacher n) t) μ := fun k _ ↦ by
      refine Integrable.const_mul ?_ (c k)
      refine (Integrable.of_bound (measurable_rademacher n).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_rademacher])).indicator
          measurableSet_Ico
    have hfun_eq : (fun t ↦ rademacher n t * s t) =
        fun t ↦ ∑ k : Fin (2 ^ N), c k * (dyadicIco N k).indicator (rademacher n) t := by
      funext t
      dsimp [s]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases ht : t ∈ dyadicIco N k <;> simp [ht]; ring
    rw [hfun_eq, MeasureTheory.integral_finsetSum _ hterm_int]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hm : MeasurableSet (dyadicIco N k) := measurableSet_Ico
    rw [integral_const_mul, integral_indicator hm,
      setIntegral_rademacher_dyadicIco_eq_zero (by omega) k.isLt, mul_zero]
  have hr_bdd : ∀ (f : ℝ → ℝ), Integrable f μ → Integrable (fun t ↦ rademacher n t * f t) μ :=
    fun f hf ↦ by
      refine hf.bdd_mul (measurable_rademacher n).aestronglyMeasurable (Filter.Eventually.of_forall
        fun t ↦ by rw [Real.norm_eq_abs, abs_rademacher])
  have hs_int : Integrable s μ := Integrable.of_bound hs_meas.aestronglyMeasurable
    (∑ k : Fin (2 ^ N), |c k|) (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]
      calc |s t| ≤ ∑ k : Fin (2 ^ N), |c k * (dyadicIco N k).indicator (fun _ ↦ 1) t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (2 ^ N), |c k| := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; by_cases ht : t ∈ dyadicIco N k <;> simp [ht, abs_nonneg])
  have hdiff : ∫ t, rademacher n t * g t ∂μ = ∫ t, rademacher n t * (g t - s t) ∂μ := by
    have hsub : ∫ t, rademacher n t * (g t - s t) ∂μ =
        (∫ t, rademacher n t * g t ∂μ) - ∫ t, rademacher n t * s t ∂μ := by
      simp_rw [mul_sub]
      exact integral_sub (hr_bdd g hg) (hr_bdd s hs_int)
    rw [hsub, hrs_zero, sub_zero]
  rw [Real.dist_eq, sub_zero, hdiff]
  calc |∫ t, rademacher n t * (g t - s t) ∂μ|
      = ‖∫ t, rademacher n t * (g t - s t) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, ‖rademacher n t * (g t - s t)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ t, |g t - s t| ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_rademacher, one_mul]
    _ ≤ ε / 2 := hstep
    _ < ε := half_lt_self hε

private lemma lp_one_norm_eq_integral_abs_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : MeasureTheory.Lp ℝ 1 μ) : ‖u‖ = ∫ t, |(u : α → ℝ) t| ∂μ := by
  have hu_int : Integrable (u : α → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp u)
  have habs_int : Integrable (fun t ↦ |(u : α → ℝ) t|) μ := hu_int.abs
  have hlin : ∫ t, |(u : α → ℝ) t| ∂μ = (∫⁻ t, ENNReal.ofReal |(u : α → ℝ) t| ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      habs_int.aestronglyMeasurable
  rw [hlin, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  congr 1
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun t ↦ Real.eNorm_eq_ofReal_abs _)

/-- The Lebesgue space `L₁([0, 1])` is weakly almost square (`WASQ`), witnessed by Rademacher
perturbations of any unit vector. -/
theorem isWASQ_L1_Icc :
    NormedSpace.IsWASQ
      (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  rw [NormedSpace.isWASQ_iff]
  intro y hy
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_val : μ Set.univ = 1 := by simp [μ]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_val⟩
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hy_int : Integrable (y : ℝ → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp y)
  have hx_memLp : ∀ n : ℕ, MemLp (fun t ↦ rademacher n t * (y : ℝ → ℝ) t) 1 μ := fun n ↦ by
    refine (Lp.memLp y).mono ((measurable_rademacher n).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable y)) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_rademacher, one_mul]
  let x : ℕ → MeasureTheory.Lp ℝ 1 μ := fun n ↦ (hx_memLp n).toLp _
  have hx_coe : ∀ n, (x n : ℝ → ℝ) =ᵐ[μ] fun t ↦ rademacher n t * (y : ℝ → ℝ) t :=
    fun n ↦ (hx_memLp n).coeFn_toLp
  have hx_norm : ∀ n, ‖x n‖ = 1 := fun n ↦ by
    rw [← hy_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (x n)) (Lp.aestronglyMeasurable y) ?_
    filter_upwards [hx_coe n] with t ht
    rw [ht, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_rademacher, one_mul]
  have hr_int : Integrable (fun t ↦ |(y : ℝ → ℝ) t|) μ := hy_int.abs
  have hr_tendsto : Tendsto (fun n ↦ ∫ t, rademacher n t * |(y : ℝ → ℝ) t| ∂μ) atTop (𝓝 0) :=
    rademacher_integral_tendsto_zero (fun t ↦ |(y : ℝ → ℝ) t|) hr_int
  have hr_prod_int : ∀ n, Integrable (fun t ↦ rademacher n t * |(y : ℝ → ℝ) t|) μ := fun n ↦
    hr_int.bdd_mul (measurable_rademacher n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_rademacher])
  have hy_abs_int : ∫ t, |(y : ℝ → ℝ) t| ∂μ = 1 := by
    rw [← lp_one_norm_eq_integral_abs_local y, hy_norm]
  have hadd_eq : ∀ n, ‖y + x n‖ = 1 + ∫ t, rademacher n t * |(y : ℝ → ℝ) t| ∂μ := fun n ↦ by
    rw [lp_one_norm_eq_integral_abs_local (y + x n)]
    have hcongr : (fun t ↦ |(⇑(y + x n) : ℝ → ℝ) t|) =ᵐ[μ]
        fun t ↦ |(y : ℝ → ℝ) t| + rademacher n t * |(y : ℝ → ℝ) t| := by
      filter_upwards [Lp.coeFn_add y (x n), hx_coe n] with t hadd ht
      rw [hadd, Pi.add_apply, ht]
      rcases rademacher_eq_one_or_neg_one n t with hr | hr
      · rw [hr, one_mul, one_mul, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          two_mul]
      · rw [hr, neg_one_mul, neg_one_mul, add_neg_cancel, abs_zero, add_neg_cancel]
    rw [integral_congr_ae hcongr, integral_add hr_int (hr_prod_int n), hy_abs_int]
  have hsub_eq : ∀ n, ‖y - x n‖ = 1 - ∫ t, rademacher n t * |(y : ℝ → ℝ) t| ∂μ := fun n ↦ by
    rw [lp_one_norm_eq_integral_abs_local (y - x n)]
    have hcongr : (fun t ↦ |(⇑(y - x n) : ℝ → ℝ) t|) =ᵐ[μ]
        fun t ↦ |(y : ℝ → ℝ) t| - rademacher n t * |(y : ℝ → ℝ) t| := by
      filter_upwards [Lp.coeFn_sub y (x n), hx_coe n] with t hsub ht
      rw [hsub, Pi.sub_apply, ht]
      rcases rademacher_eq_one_or_neg_one n t with hr | hr
      · rw [hr, one_mul, one_mul, sub_self, abs_zero, sub_self]
      · rw [hr, neg_one_mul, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, ← two_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]
    rw [integral_congr_ae hcongr, integral_sub hr_int (hr_prod_int n), hy_abs_int]
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 μ) (x n)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 μ)) = toWeakSpace ℝ _ 0 :=
      (map_zero (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 μ))).symm
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    rw [map_zero, Metric.tendsto_atTop]
    intro ε hε
    let ε₁ : ℝ := ε / (2 * (‖φ‖ + 1))
    obtain ⟨N, c, hstep⟩ := exists_dyadic_step_integral_sub_le hy_int (by positivity : 0 < ε₁)
    let indMemLp1 (k : Fin (2 ^ N)) (n : ℕ) :
        MemLp (fun t ↦ rademacher n t * (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t) 1 μ := by
      refine MemLp.of_bound
        ((measurable_rademacher n).mul
          (measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_rademacher, one_mul]
      by_cases ht : t ∈ dyadicIco N k <;> simp [ht]
    let indL1 : Fin (2 ^ N) → ℕ → MeasureTheory.Lp ℝ 1 μ := fun k n ↦ (indMemLp1 k n).toLp _
    let s_n : ℕ → MeasureTheory.Lp ℝ 1 μ := fun n ↦ ∑ k : Fin (2 ^ N), c k • indL1 k n
    have hsn_diff : ∀ n, ‖x n - s_n n‖ ≤ ε₁ := fun n ↦ by
      rw [lp_one_norm_eq_integral_abs_local (x n - s_n n)]
      have hcongr : (fun t ↦ |(⇑(x n - s_n n) : ℝ → ℝ) t|) =ᵐ[μ]
          fun t ↦ |(y : ℝ → ℝ) t -
            ∑ k : Fin (2 ^ N), c k * (dyadicIco N k).indicator (fun _ ↦ 1) t| := by
        have hsum_ae : (⇑(s_n n) : ℝ → ℝ) =ᵐ[μ] fun t ↦
            ∑ k : Fin (2 ^ N), c k * (rademacher n t *
              (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t) := by
          have hind_ae : ∀ k : Fin (2 ^ N), (⇑(c k • indL1 k n) : ℝ → ℝ) =ᵐ[μ]
              fun t ↦ c k * (rademacher n t * (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t) :=
            fun k ↦ (Lp.coeFn_smul (c k) (indL1 k n)).trans
              (((indMemLp1 k n).coeFn_toLp).mono fun t ht ↦ by
                dsimp [indL1]
                rw [ht])
          have hfin_ae := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin (2 ^ N)))
            (fun k ↦ c k • indL1 k n)
          filter_upwards [hfin_ae, ae_all_iff.mpr hind_ae] with t ht hk
          rw [ht]
          exact Finset.sum_congr rfl fun k _ ↦ hk k
        filter_upwards [Lp.coeFn_sub (x n) (s_n n), hx_coe n, hsum_ae] with t hsub hx ht_s
        rw [hsub, Pi.sub_apply, hx, ht_s]
        have heq : rademacher n t * (y : ℝ → ℝ) t -
            ∑ k : Fin (2 ^ N), c k * (rademacher n t *
              (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t) =
            rademacher n t * ((y : ℝ → ℝ) t -
              ∑ k : Fin (2 ^ N), c k * (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t) := by
          rw [mul_sub, Finset.mul_sum]
          refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
        rw [heq, abs_mul, abs_rademacher, one_mul]
      rw [integral_congr_ae hcongr]
      exact hstep
    have hphi_diff : ∀ n, |φ (x n) - φ (s_n n)| < ε / 2 := fun n ↦ by
      calc |φ (x n) - φ (s_n n)| = |φ (x n - s_n n)| := by rw [map_sub]
        _ ≤ ‖φ‖ * ‖x n - s_n n‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * ε₁ := mul_le_mul_of_nonneg_left (hsn_diff n) (norm_nonneg _)
        _ < ε / 2 := by
            dsimp [ε₁]
            have hden : 0 < ‖φ‖ + 1 := by positivity
            have hnorm_lt : ‖φ‖ / (‖φ‖ + 1) < 1 := (div_lt_one hden).mpr (by linarith)
            calc ‖φ‖ * (ε / (2 * (‖φ‖ + 1))) = (ε / 2) * (‖φ‖ / (‖φ‖ + 1)) := by
                  field_simp
              _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hnorm_lt (by positivity)
              _ = ε / 2 := mul_one _
    let toL1 : MeasureTheory.Lp ℝ 2 μ → MeasureTheory.Lp ℝ 1 μ := fun u ↦
      ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (u : ℝ → ℝ)
    let ι₂₁ : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ :=
      LinearMap.mkContinuous
        { toFun := toL1
          map_add' := fun u v ↦ Lp.ext <| by
            filter_upwards
              [((Lp.memLp (u + v)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp,
               ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp,
               ((Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp,
               Lp.coeFn_add u v, Lp.coeFn_add (toL1 u) (toL1 v)]
              with t h1 h2 h3 h4 h5
            change (⇑(toL1 (u + v)) : ℝ → ℝ) t = _
            have h1' : (⇑(toL1 (u + v)) : ℝ → ℝ) t = (⇑(u + v) : ℝ → ℝ) t := h1
            have h2' : (⇑(toL1 u) : ℝ → ℝ) t = (⇑u : ℝ → ℝ) t := h2
            have h3' : (⇑(toL1 v) : ℝ → ℝ) t = (⇑v : ℝ → ℝ) t := h3
            rw [h1', h4, Pi.add_apply, h5, Pi.add_apply, h2', h3']
          map_smul' := fun r u ↦ Lp.ext <| by
            filter_upwards
              [((Lp.memLp (r • u)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp,
               ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp,
               Lp.coeFn_smul r u, Lp.coeFn_smul r (toL1 u)]
              with t h1 h2 h3 h4
            change (⇑(toL1 (r • u)) : ℝ → ℝ) t = _
            have h1' : (⇑(toL1 (r • u)) : ℝ → ℝ) t = (⇑(r • u) : ℝ → ℝ) t := h1
            have h2' : (⇑(toL1 u) : ℝ → ℝ) t = (⇑u : ℝ → ℝ) t := h2
            rw [h1', h3, Pi.smul_apply, RingHom.id_apply, h4, Pi.smul_apply, h2'] }
        1 fun u ↦ by
          rw [one_mul, Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
          have hcongr : eLpNorm (toL1 u : ℝ → ℝ) 1 μ = eLpNorm (u : ℝ → ℝ) 1 μ :=
            eLpNorm_congr_ae (((Lp.memLp u).mono_exponent
              (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp)
          change eLpNorm (toL1 u : ℝ → ℝ) 1 μ ≤ eLpNorm (u : ℝ → ℝ) 2 μ
          rw [hcongr]
          exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    let ψ : StrongDual ℝ (MeasureTheory.Lp ℝ 2 μ) := φ.comp ι₂₁
    let gDual : MeasureTheory.Lp ℝ 2 μ :=
      (InnerProductSpace.toDual ℝ (MeasureTheory.Lp ℝ 2 μ)).symm ψ
    let α : ℝ := Real.sqrt ((2 : ℝ) ^ N)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = (2 : ℝ) ^ N := Real.sq_sqrt (by positivity)
    have hterm_zero : ∀ k : Fin (2 ^ N), Tendsto (fun n ↦ φ (indL1 k n)) atTop (𝓝 0) := fun k ↦ by
      have hw_memLp : ∀ m : ℕ, MemLp (fun t ↦ α * (rademacher (N + 1 + m) t *
          (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t)) 2 μ := fun m ↦ by
        refine MemLp.of_bound ((aestronglyMeasurable_const.mul
          ((measurable_rademacher _).aestronglyMeasurable.mul
            (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable))) α
          (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα_pos, abs_mul, abs_rademacher, one_mul]
        by_cases ht : t ∈ dyadicIco N k <;> simp [ht, hα_pos.le]
      let w : ℕ → MeasureTheory.Lp ℝ 2 μ := fun m ↦ (hw_memLp m).toLp _
      have hw_coe : ∀ m, (w m : ℝ → ℝ) =ᵐ[μ] fun t ↦ α * (rademacher (N + 1 + m) t *
          (dyadicIco N k).indicator (fun _ ↦ (1 : ℝ)) t) := fun m ↦ (hw_memLp m).coeFn_toLp
      have hinner_eq : ∀ m₁ m₂ : ℕ, ⟪w m₁, w m₂⟫ = α ^ 2 *
          ∫ t in dyadicIco N k, rademacher (N + 1 + m₁) t * rademacher (N + 1 + m₂) t ∂μ :=
        fun m₁ m₂ ↦ by
          rw [L2.inner_def]
          have hcongr : (fun t ↦ ⟪(w m₁ : ℝ → ℝ) t, (w m₂ : ℝ → ℝ) t⟫) =ᵐ[μ]
              (dyadicIco N k).indicator (fun t ↦ α ^ 2 *
                (rademacher (N + 1 + m₁) t * rademacher (N + 1 + m₂) t)) := by
            filter_upwards [hw_coe m₁, hw_coe m₂] with t hm₁ hm₂
            rw [hm₁, hm₂, RCLike.inner_apply, starRingEnd_apply, star_trivial]
            by_cases ht : t ∈ dyadicIco N k
            · simp [ht]; ring
            · simp [ht]
          have hm : MeasurableSet (dyadicIco N k) := measurableSet_Ico
          rw [integral_congr_ae hcongr, integral_indicator hm, integral_const_mul]
      have hw_orth : Orthonormal ℝ w := by
        refine ⟨fun m ↦ ?_, fun m₁ m₂ hne ↦ ?_⟩
        · have hsq : ‖w m‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, hinner_eq m m]
            have hm : MeasurableSet (dyadicIco N k) := measurableSet_Ico
            have hcongr : ∫ t in dyadicIco N k,
                rademacher (N + 1 + m) t * rademacher (N + 1 + m) t ∂μ =
                ∫ _ in dyadicIco N k, (1 : ℝ) ∂μ := by
              refine MeasureTheory.setIntegral_congr_fun hm fun t _ ↦ ?_
              rcases rademacher_eq_one_or_neg_one (N + 1 + m) t with hr | hr <;> simp [hr]
            have hμ_k : μ (dyadicIco N k) = MeasureTheory.volume (dyadicIco N k) := by
              dsimp [μ]
              rw [Measure.restrict_apply hm, Set.inter_eq_left.mpr (dyadicIco_subset_Icc k.isLt)]
            rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
              MeasureTheory.measureReal_def, hμ_k, volume_dyadicIco,
              ENNReal.toReal_ofReal (by positivity), hα_sq]
            have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            exact mul_inv_cancel₀ hpow.ne'
          nlinarith [norm_nonneg (w m)]
        · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · rw [hinner_eq m₁ m₂,
              setIntegral_rademacher_mul_dyadicIco_eq_zero (by omega) (by omega) k.isLt, mul_zero]
          · rw [real_inner_comm, hinner_eq m₂ m₁,
              setIntegral_rademacher_mul_dyadicIco_eq_zero (by omega) (by omega) k.isLt, mul_zero]
      have hsum := hw_orth.inner_products_summable gDual
      have hinner_lim : Tendsto (fun m ↦ ⟪w m, gDual⟫) atTop (𝓝 0) := by
        have hsq_lim : Tendsto (fun m ↦ ‖⟪w m, gDual⟫‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
        have hnorm_lim : Tendsto (fun m ↦ ‖⟪w m, gDual⟫‖) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop] at hsq_lim ⊢
          intro η hη
          obtain ⟨M, hM⟩ := hsq_lim (η ^ 2) (by positivity)
          refine ⟨M, fun m hm ↦ ?_⟩
          have h := hM m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          nlinarith [norm_nonneg ⟪w m, gDual⟫]
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
      have hw_L1 : ∀ m, ι₂₁ (w m) = α • indL1 k (N + 1 + m) := fun m ↦ Lp.ext <| by
        filter_upwards
          [((Lp.memLp (w m)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp,
           hw_coe m, Lp.coeFn_smul α (indL1 k (N + 1 + m)), (indMemLp1 k (N + 1 + m)).coeFn_toLp]
          with t h1 h2 h3 h4
        change (⇑(toL1 (w m)) : ℝ → ℝ) t = _
        have h1' : (⇑(toL1 (w m)) : ℝ → ℝ) t = (⇑(w m) : ℝ → ℝ) t := h1
        rw [h1', h2, h3, Pi.smul_apply, smul_eq_mul, h4]
      have hphi_shift : (fun m ↦ φ (indL1 k (N + 1 + m))) = fun m ↦ α⁻¹ * ⟪w m, gDual⟫ := by
        funext m
        have hsymm : ⟪w m, gDual⟫ = ψ (w m) := by
          rw [real_inner_comm]
          exact InnerProductSpace.toDual_symm_apply
        rw [hsymm]
        change _ = α⁻¹ * φ (ι₂₁ (w m))
        rw [hw_L1 m, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hα_pos.ne']
      rw [← tendsto_add_atTop_iff_nat (N + 1)]
      have heq_shift : (fun m ↦ φ (indL1 k (m + (N + 1)))) = fun m ↦ φ (indL1 k (N + 1 + m)) :=
        funext fun m ↦ by rw [Nat.add_comm]
      rw [heq_shift, hphi_shift]
      simpa using (tendsto_const_nhds (x := α⁻¹)).mul hinner_lim
    have hsn_lim : Tendsto (fun n ↦ φ (s_n n)) atTop (𝓝 0) := by
      have hfun : (fun n ↦ φ (s_n n)) = fun n ↦ ∑ k : Fin (2 ^ N), c k * φ (indL1 k n) := by
        funext n
        dsimp [s_n]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hfun]
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (2 ^ N))) fun k _ ↦
        (tendsto_const_nhds (x := c k)).mul (hterm_zero k)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsn_lim (ε / 2) (by positivity)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 : |φ (s_n n)| < ε / 2 := by simpa [Real.dist_eq] using hM n hn
    have h2 : |φ (x n) - φ (s_n n)| < ε / 2 := hphi_diff n
    have htri : |φ (x n)| ≤ |φ (x n) - φ (s_n n)| + |φ (s_n n)| := by
      calc |φ (x n)| = |(φ (x n) - φ (s_n n)) + φ (s_n n)| := by ring_nf
        _ ≤ |φ (x n) - φ (s_n n)| + |φ (s_n n)| := abs_add_le _ _
    rw [Real.dist_eq, sub_zero]
    linarith
  refine ⟨x, hweak, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr fun n ↦ (hx_norm n).symm
  · simp_rw [hadd_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr_tendsto
  · simp_rw [hsub_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto

/-- The Lebesgue space `L₁([0, 1])` has the diameter two property (`D2P`), via `isWASQ_L1_Icc`. -/
theorem hasD2P_L1_Icc :
    NormedSpace.HasD2P
      (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_val : μ Set.univ = 1 := by simp [μ]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_val]; exact ENNReal.one_lt_top⟩
  let oneLp : MeasureTheory.Lp ℝ 1 μ := (memLp_const (1 : ℝ)).toLp _
  have hone_ne : oneLp ≠ 0 := fun h0 ↦ by
    have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
      ((memLp_const (1 : ℝ)).coeFn_toLp).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 1 μ)
    have hnull : μ Set.univ = 0 := by simpa using ae_iff.mp hae
    exact one_ne_zero (hμ_val.symm.trans hnull)
  have : Nontrivial (MeasureTheory.Lp ℝ 1 μ) := nontrivial_of_ne oneLp 0 hone_ne
  exact isWASQ_L1_Icc.hasD2P

end L1IccWitness

end Papers.arxiv_2210_13306

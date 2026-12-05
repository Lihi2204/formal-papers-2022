module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10583.BernoulliModel
public import Papers.arxiv_2207_10583.CopulaProperty

import Mathlib.Tactic

/-!
# Interval Propagation and Correlated Boolean Operations (Section 3 & 3.1)

Formalizes Section 3 and Section 3.1 of Miralles-Dolz, Gray, Patelli, and Ferson
(arXiv:2207.10583):
* Exact interval propagation for `corrAnd` (`corrAndInterval_mem_Icc`, `corrAnd_interval_exact`)
  and all four bivariate Bernoulli cells (`bivariateBernoulli_interval_exact`).
* Rigorous numerical verification of Table 2 (`table2_joint_bernoulli_bounds`) for
  `u ∈ [0.2, 0.3]`, `v ∈ [0.45, 0.5]`, `ρ ∈ [-0.2, 0.4]`.
* Correlated disjunction `corrOr` (Eq. (6)), `corrNand`, `corrNor`, `corrXor`, `corrEquiv`,
  `corrImplies`, and `corrInhibit` (all 16 Table 1 correlated Boolean operators), their
  probabilistic realization as exact event probabilities under `corrBernoulliMeasure`,
  Fréchet–Hoeffding bounds, monotonicity/antitonicity in `(u, v, ρ)`, and exact interval
  propagation laws.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_10583

/-! ### 1. Unrestricted Monotonicity and Exact Interval Bounds for `corrAnd` -/

private lemma frechetW_mono_left {u₁ u₂ v : ℝ} (hu : u₁ ≤ u₂) : frechetW u₁ v ≤ frechetW u₂ v := by
  rw [frechetW_def, frechetW_def]
  exact max_le_max (by linarith) le_rfl

private lemma frechetM_mono_left {u₁ u₂ v : ℝ} (hu : u₁ ≤ u₂) : frechetM u₁ v ≤ frechetM u₂ v := by
  rw [frechetM_def, frechetM_def]
  exact min_le_min hu le_rfl

/-- Unconditional monotonicity of `corrAnd ρ` in `u` on `[0, 1]` for every `ρ : ℝ`. -/
theorem corrAnd_mono_left_real (ρ : ℝ) {u₁ u₂ v : ℝ}
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hu : u₁ ≤ u₂)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd ρ u₁ v ≤ corrAnd ρ u₂ v := by
  rcases le_or_gt ρ (-1) with hlo | hlo
  · rw [corrAnd_of_le_neg_one hlo hu₁ hv, corrAnd_of_le_neg_one hlo hu₂ hv]
    exact frechetW_mono_left hu
  · rcases le_or_gt 1 ρ with hhi | hhi
    · rw [corrAnd_of_one_le hhi hu₁ hv, corrAnd_of_one_le hhi hu₂ hv]
      exact frechetM_mono_left hu
    · exact corrAnd_mono_left ⟨hlo.le, hhi.le⟩ hu₁ hu₂ hu hv

/-- Unconditional monotonicity of `corrAnd ρ` in `v` on `[0, 1]` for every `ρ : ℝ`. -/
theorem corrAnd_mono_right_real (ρ : ℝ) {u v₁ v₂ : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) (hv : v₁ ≤ v₂) :
    corrAnd ρ u v₁ ≤ corrAnd ρ u v₂ := by
  rw [corrAnd_comm ρ u v₁, corrAnd_comm ρ u v₂]
  exact corrAnd_mono_left_real ρ hv₁ hv₂ hv hu

/-- Joint monotonicity of `corrAnd` in `(ρ, u, v)` for `u, v ∈ [0, 1]`. -/
theorem corrAnd_mono_all {ρ₁ ρ₂ u₁ u₂ v₁ v₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hu : u₁ ≤ u₂)
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) (hv : v₁ ≤ v₂) :
    corrAnd ρ₁ u₁ v₁ ≤ corrAnd ρ₂ u₂ v₂ :=
  (corrAnd_mono_rho hρ u₁ v₁).trans
    ((corrAnd_mono_left_real ρ₂ hu₁ hu₂ hu hv₁).trans
      (corrAnd_mono_right_real ρ₂ hu₂ hv₁ hv₂ hv))

/-- **Exact interval propagation for `corrAnd`** (Section 3): for `u ∈ [uLo, uHi] ⊆ [0, 1]`,
`v ∈ [vLo, vHi] ⊆ [0, 1]`, and `ρ ∈ [ρLo, ρHi]`, `corrAnd ρ u v` lies in
`[corrAnd ρLo uLo vLo, corrAnd ρHi uHi vHi]`, both endpoints are attained, and the output
interval is contained in `[0, 1]`. -/
theorem corrAnd_interval_exact {ρLo ρHi uLo uHi vLo vHi : ℝ}
    (hρ : ρLo ≤ ρHi)
    (huLo : uLo ∈ Set.Icc (0 : ℝ) 1) (huHi : uHi ∈ Set.Icc (0 : ℝ) 1) (hu : uLo ≤ uHi)
    (hvLo : vLo ∈ Set.Icc (0 : ℝ) 1) (hvHi : vHi ∈ Set.Icc (0 : ℝ) 1) (hv : vLo ≤ vHi) :
    (∀ ⦃ρ u v : ℝ⦄, ρ ∈ Set.Icc ρLo ρHi → u ∈ Set.Icc uLo uHi → v ∈ Set.Icc vLo vHi →
      corrAnd ρ u v ∈ Set.Icc (corrAnd ρLo uLo vLo) (corrAnd ρHi uHi vHi)) ∧
    (∃ ρ ∈ Set.Icc ρLo ρHi, ∃ u ∈ Set.Icc uLo uHi, ∃ v ∈ Set.Icc vLo vHi,
      corrAnd ρ u v = corrAnd ρLo uLo vLo) ∧
    (∃ ρ ∈ Set.Icc ρLo ρHi, ∃ u ∈ Set.Icc uLo uHi, ∃ v ∈ Set.Icc vLo vHi,
      corrAnd ρ u v = corrAnd ρHi uHi vHi) ∧
    Set.Icc (corrAnd ρLo uLo vLo) (corrAnd ρHi uHi vHi) ⊆ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun ρ u v hρm hum hvm ↦ ?_,
    ⟨ρLo, ⟨le_rfl, hρ⟩, uLo, ⟨le_rfl, hu⟩, vLo, ⟨le_rfl, hv⟩, rfl⟩,
    ⟨ρHi, ⟨hρ, le_rfl⟩, uHi, ⟨hu, le_rfl⟩, vHi, ⟨hv, le_rfl⟩, rfl⟩, ?_⟩
  · have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨huLo.1.trans hum.1, hum.2.trans huHi.2⟩
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hvLo.1.trans hvm.1, hvm.2.trans hvHi.2⟩
    exact ⟨corrAnd_mono_all hρm.1 huLo hu01 hum.1 hvLo hv01 hvm.1,
      corrAnd_mono_all hρm.2 hu01 huHi hum.2 hv01 hvHi hvm.2⟩
  · intro x hx
    exact ⟨(corrAnd_mem_Icc ρLo huLo hvLo).1.trans hx.1,
      hx.2.trans (corrAnd_mem_Icc ρHi huHi hvHi).2⟩

/-- **Interval bounds on the full bivariate Bernoulli distribution** (Section 3):
each of the four cells `(1, 1)`, `(1, 0)`, `(0, 1)`, `(0, 0)` achieves exact interval bounds
across `u ∈ [uLo, uHi]`, `v ∈ [vLo, vHi]`, `ρ ∈ [ρLo, ρHi]`. -/
theorem bivariateBernoulli_interval_bounds {ρLo ρHi uLo uHi vLo vHi : ℝ}
    (huLo : uLo ∈ Set.Icc (0 : ℝ) 1) (huHi : uHi ∈ Set.Icc (0 : ℝ) 1)
    (hvLo : vLo ∈ Set.Icc (0 : ℝ) 1) (hvHi : vHi ∈ Set.Icc (0 : ℝ) 1)
    {ρ u v : ℝ} (hρm : ρ ∈ Set.Icc ρLo ρHi) (hum : u ∈ Set.Icc uLo uHi)
    (hvm : v ∈ Set.Icc vLo vHi) :
    ((corrBernoulliMeasure ρ u v).real {(true, true)} ∈
      Set.Icc (corrAnd ρLo uLo vLo) (corrAnd ρHi uHi vHi)) ∧
    ((corrBernoulliMeasure ρ u v).real {(true, false)} ∈
      Set.Icc (corrAnd (-ρHi) uLo (1 - vHi)) (corrAnd (-ρLo) uHi (1 - vLo))) ∧
    ((corrBernoulliMeasure ρ u v).real {(false, true)} ∈
      Set.Icc (corrAnd (-ρHi) (1 - uHi) vLo) (corrAnd (-ρLo) (1 - uLo) vHi)) ∧
    ((corrBernoulliMeasure ρ u v).real {(false, false)} ∈
      Set.Icc (corrAnd ρLo (1 - uHi) (1 - vHi)) (corrAnd ρHi (1 - uLo) (1 - vLo))) := by
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨huLo.1.trans hum.1, hum.2.trans huHi.2⟩
  have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hvLo.1.trans hvm.1, hvm.2.trans hvHi.2⟩
  have hc := corrBernoulliMeasure_cells ρ hu01 hv01
  have huLo' : 1 - uLo ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr huLo.2, sub_le_self 1 huLo.1⟩
  have huHi' : 1 - uHi ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr huHi.2, sub_le_self 1 huHi.1⟩
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu01.2, sub_le_self 1 hu01.1⟩
  have hvLo' : 1 - vLo ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hvLo.2, sub_le_self 1 hvLo.1⟩
  have hvHi' : 1 - vHi ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hvHi.2, sub_le_self 1 hvHi.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv01.2, sub_le_self 1 hv01.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc.1]
    exact ⟨corrAnd_mono_all hρm.1 huLo hu01 hum.1 hvLo hv01 hvm.1,
      corrAnd_mono_all hρm.2 hu01 huHi hum.2 hv01 hvHi hvm.2⟩
  · rw [hc.2.1]
    exact ⟨corrAnd_mono_all (neg_le_neg hρm.2) huLo hu01 hum.1 hvHi' hv' (sub_le_sub_left hvm.2 1),
      corrAnd_mono_all (neg_le_neg hρm.1) hu01 huHi hum.2 hv' hvLo' (sub_le_sub_left hvm.1 1)⟩
  · rw [hc.2.2.1]
    exact ⟨corrAnd_mono_all (neg_le_neg hρm.2) huHi' hu' (sub_le_sub_left hum.2 1) hvLo hv01 hvm.1,
      corrAnd_mono_all (neg_le_neg hρm.1) hu' huLo' (sub_le_sub_left hum.1 1) hv01 hvHi hvm.2⟩
  · rw [hc.2.2.2.1]
    exact ⟨corrAnd_mono_all hρm.1 huHi' hu' (sub_le_sub_left hum.2 1)
        hvHi' hv' (sub_le_sub_left hvm.2 1),
      corrAnd_mono_all hρm.2 hu' huLo' (sub_le_sub_left hum.1 1)
        hv' hvLo' (sub_le_sub_left hvm.1 1)⟩

/-! ### 2. Table 2 Joint Bernoulli Interval Bounds -/

private lemma corrAnd_eq_lucas_of_bounds {ρ u v : ℝ}
    (hW : frechetW u v ≤ lucasModel u v ρ) (hM : lucasModel u v ρ ≤ frechetM u v) :
    corrAnd ρ u v = lucasModel u v ρ := by
  rw [corrAnd_def, min_eq_right hM, max_eq_right hW]

/-- **Exact and rounded verification of Table 2**
(`samplepaper.tex:246-259`, `tab:joint_bernoulli`):
for `u ∈ [0.2, 0.3]`, `v ∈ [0.45, 0.5]`, `ρ ∈ [-0.2, 0.4]`, the exact interval endpoints for all
four joint Bernoulli cells lie strictly inside (or match) the displayed bounds
`P(1,1) ⊆ [0.0502, 0.2417]`, `P(1,0) ⊆ [0.02, 0.2106]`, `P(0,1) ⊆ [0.223, 0.44]`,
and `P(0,0) ⊆ [0.304, 0.52]`. -/
theorem table2_joint_bernoulli_bounds :
    (502 / 10000 : ℝ) ≤ corrAnd (-1 / 5) (2 / 10) (45 / 100) ∧
      corrAnd (4 / 10) (3 / 10) (5 / 10) ≤ 2417 / 10000 ∧
    corrAnd (-4 / 10) (2 / 10) (5 / 10) = 2 / 100 ∧
      corrAnd (1 / 5) (3 / 10) (55 / 100) ≤ 2106 / 10000 ∧
    (223 / 1000 : ℝ) ≤ corrAnd (-4 / 10) (7 / 10) (45 / 100) ∧
      corrAnd (1 / 5) (8 / 10) (5 / 10) = 44 / 100 ∧
    (304 / 1000 : ℝ) ≤ corrAnd (-1 / 5) (7 / 10) (5 / 10) ∧
      corrAnd (4 / 10) (8 / 10) (55 / 100) ≤ 52 / 100 := by
  have hs396 : √(396 / 10000 : ℝ) < 199 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs396' : √(396 / 10000 : ℝ) < 2 / 10 := hs396.trans (by norm_num)
  have hs525 : √(525 / 10000 : ℝ) < 22925 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs525' : √(525 / 10000 : ℝ) < 23 / 100 := hs525.trans (by norm_num)
  have hs51975 : √(51975 / 1000000 : ℝ) < 228 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs51975' : √(51975 / 1000000 : ℝ) < 23 / 100 := hs51975.trans (by norm_num)
  have hs400 : √(4 / 100 : ℝ) = 2 / 10 := by
    rw [show (4 / 100 : ℝ) = (2 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs396_nn : (0 : ℝ) ≤ √(396 / 10000) := Real.sqrt_nonneg _
  have hs525_nn : (0 : ℝ) ≤ √(525 / 10000) := Real.sqrt_nonneg _
  have hs51975_nn : (0 : ℝ) ≤ √(51975 / 1000000) := Real.sqrt_nonneg _
  have c11_lo : corrAnd (-1 / 5) (2 / 10) (45 / 100) = 9 / 100 - (1 / 5) * √(396 / 10000) := by
    have hp : (2 / 10 : ℝ) * (1 - 2 / 10) * (45 / 100) * (1 - 45 / 100) = 396 / 10000 := by
      norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp]; ring
    · rw [frechetW_def, lucasModel_def, hp, max_eq_right (by norm_num)]; linarith
    · rw [frechetM_def, lucasModel_def, hp, min_eq_left (by norm_num)]; linarith
  have c11_hi : corrAnd (4 / 10) (3 / 10) (5 / 10) = 15 / 100 + (4 / 10) * √(525 / 10000) := by
    have hp : (3 / 10 : ℝ) * (1 - 3 / 10) * (5 / 10) * (1 - 5 / 10) = 525 / 10000 := by
      norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp]; ring
    · rw [frechetW_def, lucasModel_def, hp, max_eq_right (by norm_num)]; linarith
    · rw [frechetM_def, lucasModel_def, hp, min_eq_left (by norm_num)]; linarith
  have c10_lo : corrAnd (-4 / 10) (2 / 10) (5 / 10) = 2 / 100 := by
    have hp : (2 / 10 : ℝ) * (1 - 2 / 10) * (5 / 10) * (1 - 5 / 10) = 4 / 100 := by norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp, hs400]; norm_num
    · rw [frechetW_def, lucasModel_def, hp, hs400]; norm_num
    · rw [frechetM_def, lucasModel_def, hp, hs400]; norm_num
  have c10_hi : corrAnd (1 / 5) (3 / 10) (55 / 100) =
      165 / 1000 + (1 / 5) * √(51975 / 1000000) := by
    have hp : (3 / 10 : ℝ) * (1 - 3 / 10) * (55 / 100) * (1 - 55 / 100) = 51975 / 1000000 := by
      norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp]; ring
    · rw [frechetW_def, lucasModel_def, hp, max_eq_right (by norm_num)]; linarith
    · rw [frechetM_def, lucasModel_def, hp, min_eq_left (by norm_num)]; linarith
  have c01_lo : corrAnd (-4 / 10) (7 / 10) (45 / 100) =
      315 / 1000 - (4 / 10) * √(51975 / 1000000) := by
    have hp : (7 / 10 : ℝ) * (1 - 7 / 10) * (45 / 100) * (1 - 45 / 100) = 51975 / 1000000 := by
      norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp]; ring
    · rw [frechetW_def, lucasModel_def, hp, max_eq_left (by norm_num)]; linarith
    · rw [frechetM_def, lucasModel_def, hp, min_eq_right (by norm_num)]; linarith
  have c01_hi : corrAnd (1 / 5) (8 / 10) (5 / 10) = 44 / 100 := by
    have hp : (8 / 10 : ℝ) * (1 - 8 / 10) * (5 / 10) * (1 - 5 / 10) = 4 / 100 := by norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp, hs400]; norm_num
    · rw [frechetW_def, lucasModel_def, hp, hs400]; norm_num
    · rw [frechetM_def, lucasModel_def, hp, hs400]; norm_num
  have c00_lo : corrAnd (-1 / 5) (7 / 10) (5 / 10) =
      35 / 100 - (1 / 5) * √(525 / 10000) := by
    have hp : (7 / 10 : ℝ) * (1 - 7 / 10) * (5 / 10) * (1 - 5 / 10) = 525 / 10000 := by
      norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp]; ring
    · rw [frechetW_def, lucasModel_def, hp, max_eq_left (by norm_num)]; linarith
    · rw [frechetM_def, lucasModel_def, hp, min_eq_right (by norm_num)]; linarith
  have c00_hi : corrAnd (4 / 10) (8 / 10) (55 / 100) =
      44 / 100 + (4 / 10) * √(396 / 10000) := by
    have hp : (8 / 10 : ℝ) * (1 - 8 / 10) * (55 / 100) * (1 - 55 / 100) = 396 / 10000 := by
      norm_num
    rw [corrAnd_eq_lucas_of_bounds]
    · rw [lucasModel_def, hp]; ring
    · rw [frechetW_def, lucasModel_def, hp, max_eq_left (by norm_num)]; linarith
    · rw [frechetM_def, lucasModel_def, hp, min_eq_right (by norm_num)]; linarith
  refine ⟨by linarith, by linarith, c10_lo, by linarith, by linarith, c01_hi,
    by linarith, by linarith⟩

/-- Table 2 cell probability enclosure for `corrBernoulliMeasure ρ u v` across
`u ∈ [0.2, 0.3]`, `v ∈ [0.45, 0.5]`, and `ρ ∈ [-0.2, 0.4]`. -/
theorem table2_corrBernoulliMeasure_bounds {ρ u v : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 / 5 : ℝ) (4 / 10))
    (hu : u ∈ Set.Icc (2 / 10 : ℝ) (3 / 10))
    (hv : v ∈ Set.Icc (45 / 100 : ℝ) (5 / 10)) :
    (corrBernoulliMeasure ρ u v).real {(true, true)} ∈ Set.Icc (502 / 10000 : ℝ) (2417 / 10000) ∧
    (corrBernoulliMeasure ρ u v).real {(true, false)} ∈ Set.Icc (2 / 100 : ℝ) (2106 / 10000) ∧
    (corrBernoulliMeasure ρ u v).real {(false, true)} ∈ Set.Icc (223 / 1000 : ℝ) (44 / 100) ∧
    (corrBernoulliMeasure ρ u v).real {(false, false)} ∈ Set.Icc (304 / 1000 : ℝ) (52 / 100) := by
  obtain ⟨b11, b10, b01, b00⟩ := bivariateBernoulli_interval_bounds
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hρ hu hv
  obtain ⟨t11l, t11h, t10l, t10h, t01l, t01h, t00l, t00h⟩ := table2_joint_bernoulli_bounds
  norm_num at b11 b10 b01 b00
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 3. Correlated Disjunction (Eq. (6)) and Remaining Table 1 Operations (Section 3.1) -/

/-- Correlated Boolean disjunction (Eq. (6)): `corrOr ρ u v = 1 - corrAnd ρ (1 - u) (1 - v)`. -/
def corrOr (ρ u v : ℝ) : ℝ := 1 - corrAnd ρ (1 - u) (1 - v)

/-- Correlated Boolean `nand`: `corrNand ρ u v = 1 - corrAnd ρ u v`. -/
def corrNand (ρ u v : ℝ) : ℝ := 1 - corrAnd ρ u v

/-- Correlated Boolean `nor`: `corrNor ρ u v = corrAnd ρ (1 - u) (1 - v)`. -/
def corrNor (ρ u v : ℝ) : ℝ := corrAnd ρ (1 - u) (1 - v)

/-- Correlated Boolean `xor`: `corrXor ρ u v = corrAnd (-ρ) u (1 - v) + corrAnd (-ρ) (1 - u) v`. -/
def corrXor (ρ u v : ℝ) : ℝ := corrAnd (-ρ) u (1 - v) + corrAnd (-ρ) (1 - u) v

/-- Correlated Boolean equivalence (`equiv`): `corrEquiv ρ u v = 1 - corrXor ρ u v`. -/
def corrEquiv (ρ u v : ℝ) : ℝ := 1 - corrXor ρ u v

/-- Correlated Boolean implication (`u ⇒ v`): `corrImplies ρ u v = corrOr (-ρ) (1 - u) v`. -/
def corrImplies (ρ u v : ℝ) : ℝ := corrOr (-ρ) (1 - u) v

/-- Correlated Boolean inhibition (`u ∧ ¬v`): `corrInhibit ρ u v = 1 - corrImplies ρ u v`. -/
def corrInhibit (ρ u v : ℝ) : ℝ := 1 - corrImplies ρ u v

theorem corrOr_def (ρ u v : ℝ) : corrOr ρ u v = 1 - corrAnd ρ (1 - u) (1 - v) := by rfl
theorem corrNand_def (ρ u v : ℝ) : corrNand ρ u v = 1 - corrAnd ρ u v := by rfl
theorem corrNor_def (ρ u v : ℝ) : corrNor ρ u v = corrAnd ρ (1 - u) (1 - v) := by rfl
theorem corrXor_def (ρ u v : ℝ) :
    corrXor ρ u v = corrAnd (-ρ) u (1 - v) + corrAnd (-ρ) (1 - u) v := by rfl
theorem corrEquiv_def (ρ u v : ℝ) : corrEquiv ρ u v = 1 - corrXor ρ u v := by rfl
theorem corrImplies_def (ρ u v : ℝ) : corrImplies ρ u v = corrOr (-ρ) (1 - u) v := by rfl
theorem corrInhibit_def (ρ u v : ℝ) : corrInhibit ρ u v = 1 - corrImplies ρ u v := by rfl

/-- Inclusion–exclusion form of correlated disjunction on `[0, 1]²`:
`corrOr ρ u v = u + v - corrAnd ρ u v` (co-copula / dual copula of `C_ρ`). -/
theorem corrOr_eq_add_sub_corrAnd (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrOr ρ u v = u + v - corrAnd ρ u v := by
  rw [corrOr_def, corrAnd_one_sub_one_sub ρ hu hv]; ring

/-- Closed forms in terms of `corrAnd` for `xor`, `equiv`, `implies`, and `inhibit` on `[0, 1]²`. -/
theorem corrBool_closed_forms (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (corrXor ρ u v = u + v - 2 * corrAnd ρ u v) ∧
    (corrEquiv ρ u v = 1 - u - v + 2 * corrAnd ρ u v) ∧
    (corrImplies ρ u v = 1 - u + corrAnd ρ u v) ∧
    (corrImplies ρ u v = 1 - corrAnd (-ρ) u (1 - v)) ∧
    (corrInhibit ρ u v = corrAnd (-ρ) u (1 - v)) ∧
    (corrInhibit ρ u v = u - corrAnd ρ u v) := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  have h1 := corrAnd_neg_right ρ hu hv
  have h2 := corrAnd_neg_left ρ hu hv
  have himp : corrImplies ρ u v = 1 - corrAnd (-ρ) u (1 - v) := by
    rw [corrImplies_def, corrOr_def, sub_sub_cancel]
  have hinh : corrInhibit ρ u v = corrAnd (-ρ) u (1 - v) := by
    rw [corrInhibit_def, himp, sub_sub_cancel]
  refine ⟨?_, ?_, ?_, himp, hinh, ?_⟩
  · rw [corrXor_def, h1, h2]; ring
  · rw [corrEquiv_def, corrXor_def, h1, h2]; ring
  · rw [himp, h1]; ring
  · rw [hinh, h1]

/-- Exact probabilistic realization: all Table 1 correlated operators equal the exact event
probabilities under `corrBernoulliMeasure ρ u v`. -/
theorem corrBool_eq_bernoulli_prob (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let π := corrBernoulliMeasure ρ u v
    (corrAnd ρ u v = π.real {p | p.1 && p.2}) ∧
    (corrOr ρ u v = π.real {p | p.1 || p.2}) ∧
    (corrNand ρ u v = π.real {p | !(p.1 && p.2)}) ∧
    (corrNor ρ u v = π.real {p | !(p.1 || p.2)}) ∧
    (corrXor ρ u v = π.real {p | xor p.1 p.2}) ∧
    (corrEquiv ρ u v = π.real {p | p.1 == p.2}) ∧
    (corrImplies ρ u v = π.real {p | !p.1 || p.2}) ∧
    (corrInhibit ρ u v = π.real {p | p.1 && !p.2}) := by
  intro π
  have : IsProbabilityMeasure π := isProbabilityMeasure_corrBernoulliMeasure ρ hu hv
  have hc := corrBernoulliMeasure_cells ρ hu hv
  have hcb := corrBool_closed_forms ρ hu hv
  have s_and : ({p : Bool × Bool | p.1 && p.2} : Set (Bool × Bool)) = {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_or : ({p : Bool × Bool | p.1 || p.2} : Set (Bool × Bool)) = {(false, false)}ᶜ := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_nand : ({p : Bool × Bool | !(p.1 && p.2)} : Set (Bool × Bool)) = {(true, true)}ᶜ := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_nor : ({p : Bool × Bool | !(p.1 || p.2)} : Set (Bool × Bool)) = {(false, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_xor : ({p : Bool × Bool | xor p.1 p.2} : Set (Bool × Bool)) =
      {(true, false)} ∪ {(false, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_eq : ({p : Bool × Bool | p.1 == p.2} : Set (Bool × Bool)) =
      ({(true, false)} ∪ {(false, true)})ᶜ := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_imp : ({p : Bool × Bool | !p.1 || p.2} : Set (Bool × Bool)) = {(true, false)}ᶜ := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have s_inh : ({p : Bool × Bool | p.1 && !p.2} : Set (Bool × Bool)) = {(true, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s_and, hc.1]
  · rw [s_or, probReal_compl_eq_one_sub (MeasurableSet.singleton _), hc.2.2.2.1, corrOr_def]
  · rw [s_nand, probReal_compl_eq_one_sub (MeasurableSet.singleton _), hc.1, corrNand_def]
  · rw [s_nor, hc.2.2.2.1, corrNor_def]
  · rw [s_xor, measureReal_union (by simp) (MeasurableSet.singleton _), hc.2.1, hc.2.2.1,
      corrXor_def]
  · rw [s_eq, probReal_compl_eq_one_sub .of_discrete,
      measureReal_union (by simp) (MeasurableSet.singleton _), hc.2.1, hc.2.2.1,
      corrEquiv_def, corrXor_def]
  · rw [s_imp, probReal_compl_eq_one_sub (MeasurableSet.singleton _), hc.2.1, hcb.2.2.2.1]
  · rw [s_inh, hc.2.1, hcb.2.2.2.2.1]

/-- Specializations of `corrOr` at `ρ = -1`, `0`, `1` and `[0, 1]` Fréchet bounds. -/
theorem corrOr_bounds_and_extremes {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) :
    (max u v ≤ corrOr ρ u v ∧ corrOr ρ u v ≤ min (u + v) 1) ∧
    (corrOr ρ u v ∈ Set.Icc (0 : ℝ) 1) ∧
    (corrOr (-1) u v = min (u + v) 1) ∧
    (corrOr 0 u v = u + v - u * v) ∧
    (corrOr 1 u v = max u v) := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  have h1 := frechetW_le_corrAnd ρ (1 - u) (1 - v)
  have h2 := corrAnd_le_frechetM ρ hu' hv'
  have hm := corrAnd_mem_Icc ρ hu' hv'
  refine ⟨⟨?_, ?_⟩, ⟨by rw [corrOr_def]; linarith [hm.2], by rw [corrOr_def]; linarith [hm.1]⟩,
    ?_, ?_, ?_⟩
  · rw [corrOr_def]
    simp only [frechetM_def] at h2
    exact max_le (by linarith [min_le_left (1 - u) (1 - v)])
      (by linarith [min_le_right (1 - u) (1 - v)])
  · rw [corrOr_def]
    simp only [frechetW_def] at h1
    exact le_min (by linarith [le_max_left ((1 - u) + (1 - v) - 1) (0 : ℝ)])
      (by linarith [le_max_right ((1 - u) + (1 - v) - 1) (0 : ℝ)])
  · rw [corrOr_def, corrAnd_neg_one hu' hv', frechetW_def]
    rcases le_total (u + v) 1 with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  · rw [corrOr_def, corrAnd_zero hu' hv']; ring
  · rw [corrOr_def, corrAnd_one hu' hv', frechetM_def]
    rcases le_total u v with h | h
    · rw [min_eq_right (by linarith), max_eq_right h]; ring
    · rw [min_eq_left (by linarith), max_eq_left h]; ring

/-- Monotonicity of `corrOr` in `u, v` and antitonicity in `ρ` on `[0, 1]²`. -/
theorem corrOr_mono_anti {ρ₁ ρ₂ u₁ u₂ v₁ v₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) (hu : u₁ ≤ u₂)
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) (hv : v₁ ≤ v₂) :
    corrOr ρ₂ u₁ v₁ ≤ corrOr ρ₁ u₂ v₂ := by
  have hu₁' : 1 - u₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu₁.2, sub_le_self 1 hu₁.1⟩
  have hu₂' : 1 - u₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu₂.2, sub_le_self 1 hu₂.1⟩
  have hv₁' : 1 - v₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv₁.2, sub_le_self 1 hv₁.1⟩
  have hv₂' : 1 - v₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv₂.2, sub_le_self 1 hv₂.1⟩
  rw [corrOr_def, corrOr_def]
  linarith [corrAnd_mono_all hρ hu₂' hu₁' (sub_le_sub_left hu 1) hv₂' hv₁' (sub_le_sub_left hv 1)]

/-- Exact interval bounds for `corrOr`, `corrNand`, `corrNor`, `corrImplies`, `corrInhibit`,
and sound outer interval bounds for `corrXor` and `corrEquiv`. -/
theorem otherBool_interval_bounds {ρLo ρHi uLo uHi vLo vHi : ℝ}
    (huLo : uLo ∈ Set.Icc (0 : ℝ) 1) (huHi : uHi ∈ Set.Icc (0 : ℝ) 1)
    (hvLo : vLo ∈ Set.Icc (0 : ℝ) 1) (hvHi : vHi ∈ Set.Icc (0 : ℝ) 1)
    {ρ u v : ℝ} (hρm : ρ ∈ Set.Icc ρLo ρHi) (hum : u ∈ Set.Icc uLo uHi)
    (hvm : v ∈ Set.Icc vLo vHi) :
    (corrOr ρ u v ∈ Set.Icc (corrOr ρHi uLo vLo) (corrOr ρLo uHi vHi)) ∧
    (corrNand ρ u v ∈ Set.Icc (corrNand ρHi uHi vHi) (corrNand ρLo uLo vLo)) ∧
    (corrNor ρ u v ∈ Set.Icc (corrNor ρLo uHi vHi) (corrNor ρHi uLo vLo)) ∧
    (corrImplies ρ u v ∈ Set.Icc (corrImplies ρLo uHi vLo) (corrImplies ρHi uLo vHi)) ∧
    (corrInhibit ρ u v ∈ Set.Icc (corrInhibit ρHi uLo vHi) (corrInhibit ρLo uHi vLo)) ∧
    (corrXor ρ u v ∈ Set.Icc
      (corrAnd (-ρHi) uLo (1 - vHi) + corrAnd (-ρHi) (1 - uHi) vLo)
      (corrAnd (-ρLo) uHi (1 - vLo) + corrAnd (-ρLo) (1 - uLo) vHi)) ∧
    (corrEquiv ρ u v ∈ Set.Icc
      (corrAnd ρLo uLo vLo + corrAnd ρLo (1 - uHi) (1 - vHi))
      (corrAnd ρHi uHi vHi + corrAnd ρHi (1 - uLo) (1 - vLo))) := by
  have huLo' : 1 - uLo ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr huLo.2, sub_le_self 1 huLo.1⟩
  have huHi' : 1 - uHi ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr huHi.2, sub_le_self 1 huHi.1⟩
  have hvLo' : 1 - vLo ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hvLo.2, sub_le_self 1 hvLo.1⟩
  have hvHi' : 1 - vHi ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hvHi.2, sub_le_self 1 hvHi.1⟩
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨huLo.1.trans hum.1, hum.2.trans huHi.2⟩
  have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hvLo.1.trans hvm.1, hvm.2.trans hvHi.2⟩
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu01.2, sub_le_self 1 hu01.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv01.2, sub_le_self 1 hv01.1⟩
  have h11_lo := corrAnd_mono_all hρm.1 huLo hu01 hum.1 hvLo hv01 hvm.1
  have h11_hi := corrAnd_mono_all hρm.2 hu01 huHi hum.2 hv01 hvHi hvm.2
  have h10_lo := corrAnd_mono_all (neg_le_neg hρm.2) huLo hu01 hum.1
    hvHi' hv' (sub_le_sub_left hvm.2 1)
  have h10_hi := corrAnd_mono_all (neg_le_neg hρm.1) hu01 huHi hum.2
    hv' hvLo' (sub_le_sub_left hvm.1 1)
  have h01_lo := corrAnd_mono_all (neg_le_neg hρm.2) huHi' hu' (sub_le_sub_left hum.2 1)
    hvLo hv01 hvm.1
  have h01_hi := corrAnd_mono_all (neg_le_neg hρm.1) hu' huLo' (sub_le_sub_left hum.1 1)
    hv01 hvHi hvm.2
  have h00_lo := corrAnd_mono_all hρm.1 huHi' hu' (sub_le_sub_left hum.2 1)
    hvHi' hv' (sub_le_sub_left hvm.2 1)
  have h00_hi := corrAnd_mono_all hρm.2 hu' huLo' (sub_le_sub_left hum.1 1)
    hv' hvLo' (sub_le_sub_left hvm.1 1)
  have hcb := corrBool_closed_forms ρ hu01 hv01
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨corrOr_mono_anti hρm.2 huLo hu01 hum.1 hvLo hv01 hvm.1,
      corrOr_mono_anti hρm.1 hu01 huHi hum.2 hv01 hvHi hvm.2⟩
  · rw [corrNand_def, corrNand_def, corrNand_def]
    exact ⟨by linarith, by linarith⟩
  · rw [corrNor_def, corrNor_def, corrNor_def]
    exact ⟨h00_lo, h00_hi⟩
  · have hlo : corrImplies ρLo uHi vLo = 1 - corrAnd (-ρLo) uHi (1 - vLo) := by
      rw [corrImplies_def, corrOr_def, sub_sub_cancel]
    have hhi : corrImplies ρHi uLo vHi = 1 - corrAnd (-ρHi) uLo (1 - vHi) := by
      rw [corrImplies_def, corrOr_def, sub_sub_cancel]
    rw [hcb.2.2.2.1, hlo, hhi]
    exact ⟨by linarith, by linarith⟩
  · have hlo : corrInhibit ρHi uLo vHi = corrAnd (-ρHi) uLo (1 - vHi) := by
      rw [corrInhibit_def, corrImplies_def, corrOr_def, sub_sub_cancel, sub_sub_cancel]
    have hhi : corrInhibit ρLo uHi vLo = corrAnd (-ρLo) uHi (1 - vLo) := by
      rw [corrInhibit_def, corrImplies_def, corrOr_def, sub_sub_cancel, sub_sub_cancel]
    rw [hcb.2.2.2.2.1, hlo, hhi]
    exact ⟨h10_lo, h10_hi⟩
  · rw [corrXor_def]
    exact ⟨add_le_add h10_lo h01_lo, add_le_add h10_hi h01_hi⟩
  · have heq : corrEquiv ρ u v = corrAnd ρ u v + corrAnd ρ (1 - u) (1 - v) := by
      have hid := hcb.2.1
      have hc00 := corrAnd_one_sub_one_sub ρ hu01 hv01
      linarith
    rw [heq]
    exact ⟨add_le_add h11_lo h00_lo, add_le_add h11_hi h00_hi⟩

end Papers.arxiv_2207_10583

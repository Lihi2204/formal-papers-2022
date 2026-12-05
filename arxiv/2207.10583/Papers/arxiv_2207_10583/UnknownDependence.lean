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

public import Papers.arxiv_2207_10583.ProbBoxConvolution

import Mathlib.Tactic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Unknown Upper-Level Dependence, Erratum 3, and Makarov Sharpness (Section 4.1)

Formalizes Section 4.1 of Miralles-Dolz, Gray, Patelli, and Ferson (arXiv:2207.10583):
* Dual Fréchet lower copula `W^d(u, v) = u + v - W(u, v) = min(u + v, 1)` (`frechetDualW`).
* Repaired unknown upper-level dependence bounds `corrAndUnknownLower`,
  `corrAndUnknownUpper`, `corrAndUnknownStrictLower`, and `corrAndUnknownStrictUpper`.
* **Erratum 3** (`erratum3_paperUnknown_disproof`, `samplepaper.tex:391-394`, Eqs. 9–10):
  refutation of the paper's `⨅`/`⨆` and `ρLo`/`ρHi` swaps on both `Uniform[0, 1]` and
  point-mass marginals.
* General soundness (`corrAndUnknown_sound`) and Makarov best-possibility / sharpness
  (`corrAndUnknown_best_possible`) over arbitrary couplings `π` of enclosed marginals `μ, ν`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2207_10583

/-! ### 1. Dual of `W` and Unknown-Dependence Bounds (Section 4.1) -/

/-- Dual of the lower Fréchet–Hoeffding copula `W`: `W^d(u, v) = u + v - W(u, v) = min(u + v, 1)`
(Section 4.1, `samplepaper.tex:396`). -/
def frechetDualW (u v : ℝ) : ℝ := min (u + v) 1

theorem frechetDualW_def (u v : ℝ) : frechetDualW u v = min (u + v) 1 := by rfl

/-- On `unitInterval²`, `frechetDualW` agrees with `Copula.frechetLower.dual`. -/
theorem frechetDualW_eq_copula_dual (u v : unitInterval) :
    frechetDualW u v = Copula.frechetLower.dual u v := by
  rw [frechetDualW_def, Copula.dual_apply, Copula.frechetLower_apply]
  rcases le_total ((u : ℝ) + v) 1 with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- **Repaired** lower CDF bound for `corrAnd` under unknown upper-level dependence (`≤ z` form,
Section 4.1). -/
def corrAndUnknownLower (X Y : ProbBox) (ρHi z : ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      corrAnd ρHi p.1 p.2 ≤ z},
    frechetW (X.lower p.1.1) (Y.lower p.1.2)

/-- **Repaired** upper CDF bound for `corrAnd` under unknown upper-level dependence (`≤ z` form,
using `unitCdfLeft` to remain sharp even in the presence of atoms). -/
def corrAndUnknownUpper (X Y : ProbBox) (ρLo z : ℝ) : ℝ :=
  if 1 ≤ z then 1
  else ⨅ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      z < corrAnd ρLo p.1 p.2},
    frechetDualW (unitCdfLeft X.upper p.1.1) (unitCdfLeft Y.upper p.1.2)

/-- Strict sublevel (`< z`) repaired unknown-dependence lower bound. -/
def corrAndUnknownStrictLower (X Y : ProbBox) (ρHi z : ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      corrAnd ρHi p.1 p.2 < z},
    frechetW (X.lower p.1.1) (Y.lower p.1.2)

/-- Strict sublevel (`< z`) repaired unknown-dependence upper bound. -/
def corrAndUnknownStrictUpper (X Y : ProbBox) (ρLo z : ℝ) : ℝ :=
  if 1 < z then 1
  else ⨅ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      z ≤ corrAnd ρLo p.1 p.2},
    frechetDualW (X.upper p.1.1) (Y.upper p.1.2)

/-- Paper's literal Eq. (9) lower bound (`samplepaper.tex:391-394`), which uses `⨅`, `ρLo`, and
the level set `= z`. -/
def paperUnknownLower (X Y : ProbBox) (ρLo z : ℝ) : ℝ :=
  ⨅ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      corrAnd ρLo p.1 p.2 = z},
    frechetW (X.lower p.1.1) (Y.lower p.1.2)

/-- Paper's literal Eq. (10) upper bound (`samplepaper.tex:391-394`), which uses `⨆`, `ρHi`, and
the level set `= z`. -/
def paperUnknownUpper (X Y : ProbBox) (ρHi z : ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      corrAnd ρHi p.1 p.2 = z},
    frechetDualW (X.upper p.1.1) (Y.upper p.1.2)

theorem corrAndUnknownLower_def (X Y : ProbBox) (ρHi z : ℝ) :
    corrAndUnknownLower X Y ρHi z =
      ⨆ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd ρHi p.1 p.2 ≤ z},
        frechetW (X.lower p.1.1) (Y.lower p.1.2) := by rfl

theorem corrAndUnknownUpper_def (X Y : ProbBox) (ρLo z : ℝ) :
    corrAndUnknownUpper X Y ρLo z =
      if 1 ≤ z then 1
      else ⨅ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          z < corrAnd ρLo p.1 p.2},
        frechetDualW (unitCdfLeft X.upper p.1.1) (unitCdfLeft Y.upper p.1.2) := by rfl

theorem corrAndUnknownStrictLower_def (X Y : ProbBox) (ρHi z : ℝ) :
    corrAndUnknownStrictLower X Y ρHi z =
      ⨆ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd ρHi p.1 p.2 < z},
        frechetW (X.lower p.1.1) (Y.lower p.1.2) := by rfl

theorem corrAndUnknownStrictUpper_def (X Y : ProbBox) (ρLo z : ℝ) :
    corrAndUnknownStrictUpper X Y ρLo z =
      if 1 < z then 1
      else ⨅ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          z ≤ corrAnd ρLo p.1 p.2},
        frechetDualW (X.upper p.1.1) (Y.upper p.1.2) := by rfl

theorem paperUnknownLower_def (X Y : ProbBox) (ρLo z : ℝ) :
    paperUnknownLower X Y ρLo z =
      ⨅ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd ρLo p.1 p.2 = z},
        frechetW (X.lower p.1.1) (Y.lower p.1.2) := by rfl

theorem paperUnknownUpper_def (X Y : ProbBox) (ρHi z : ℝ) :
    paperUnknownUpper X Y ρHi z =
      ⨆ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd ρHi p.1 p.2 = z},
        frechetDualW (X.upper p.1.1) (Y.upper p.1.2) := by rfl

/-! ### 2. Soundness of Repaired Unknown-Dependence Bounds -/

private lemma measureReal_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

private lemma prob_real_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- **General Soundness of Repaired Unknown-Dependence Bounds** (Section 4.1):
for any unit-interval p-boxes `X, Y`, enclosed marginals `μ, ν`, arbitrary coupling `π` of `μ, ν`,
and `ρ ∈ [ρLo, ρHi]`, both the `≤ z` and `< z` event probabilities lie inside the repaired
Fréchet–Makarov unknown-dependence bounds. -/
theorem corrAndUnknown_sound {X Y : ProbBox} (hX : IsUnitProbBox X) (hY : IsUnitProbBox Y)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ x, X.lower x ≤ cdf μ x ∧ cdf μ x ≤ X.upper x)
    (hν : ∀ y, Y.lower y ≤ cdf ν y ∧ cdf ν y ≤ Y.upper y)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (hπ : TauCeti.IsCoupling π μ ν)
    {ρLo ρHi ρ : ℝ} (hρ : ρ ∈ Set.Icc ρLo ρHi) (z : ℝ) :
    (corrAndUnknownLower X Y ρHi z ≤ π.real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 ≤ z} ∧
      π.real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 ≤ z} ≤ corrAndUnknownUpper X Y ρLo z) ∧
    (corrAndUnknownStrictLower X Y ρHi z ≤ π.real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 < z} ∧
      π.real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 < z} ≤ corrAndUnknownStrictUpper X Y ρLo z) := by
  have ⟨_, _, hX_hi⟩ := (isUnitProbBox_def X).mp hX
  have ⟨_, _, hY_hi⟩ := (isUnitProbBox_def Y).mp hY
  have hμ_ae := ae_mem_Icc_of_probBox hX hμ
  have hν_ae := ae_mem_Icc_of_probBox hY hν
  have hae_mem : ∀ᵐ p : ℝ × ℝ ∂π, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂π, p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp ?_
      change ∀ᵐ x ∂π.fst, x ∈ Set.Icc (0 : ℝ) 1
      rw [hπ.fst_eq]; exact hμ_ae
    have h2 : ∀ᵐ p : ℝ × ℝ ∂π, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mp ?_
      change ∀ᵐ x ∂π.snd, x ∈ Set.Icc (0 : ℝ) 1
      rw [hπ.snd_eq]; exact hν_ae
    exact h1.and h2
  have hle_meas : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      frechetW (X.lower x) (Y.lower y) ≤ π.real (Set.Iic x ×ˢ Set.Iic y) := by
    intro x _ y _
    have hf := frechetLower_le_jointCdf hπ x y
    rw [jointCdf_def] at hf
    have hW : frechetW (X.lower x) (Y.lower y) ≤ max (cdf μ x + cdf ν y - 1) 0 := by
      rw [frechetW_def]
      exact max_le_max (by linarith [(hμ x).1, (hν y).1]) le_rfl
    exact hW.trans hf
  have hlow_mem_le : ∀ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      corrAnd ρHi p.1 p.2 ≤ z},
      frechetW (X.lower p.1.1) (Y.lower p.1.2) ≤ π.real {q : ℝ × ℝ | corrAnd ρ q.1 q.2 ≤ z} := by
    rintro ⟨⟨x, y⟩, hx, hy, hz⟩
    refine (hle_meas x hx y hy).trans (measureReal_mono_ae ?_)
    filter_upwards [hae_mem] with q hq hqxy
    exact (corrAnd_mono_all hρ.2 hq.1 hx hqxy.1 hq.2 hy hqxy.2).trans hz
  have hlow_mem_lt : ∀ p : {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      corrAnd ρHi p.1 p.2 < z},
      frechetW (X.lower p.1.1) (Y.lower p.1.2) ≤ π.real {q : ℝ × ℝ | corrAnd ρ q.1 q.2 < z} := by
    rintro ⟨⟨x, y⟩, hx, hy, hz⟩
    refine (hle_meas x hx y hy).trans (measureReal_mono_ae ?_)
    filter_upwards [hae_mem] with q hq hqxy
    exact (corrAnd_mono_all hρ.2 hq.1 hx hqxy.1 hq.2 hy hqxy.2).trans_lt hz
  have hlow_le : corrAndUnknownLower X Y ρHi z ≤ π.real {q | corrAnd ρ q.1 q.2 ≤ z} := by
    rw [corrAndUnknownLower_def]
    by_cases hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ corrAnd ρHi p.1 p.2 ≤ z}
    · exact ciSup_le hlow_mem_le
    · have : IsEmpty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd ρHi p.1 p.2 ≤ z} := not_nonempty_iff.mp hne
      rw [Real.iSup_of_isEmpty]; exact measureReal_nonneg
  have hlow_lt : corrAndUnknownStrictLower X Y ρHi z ≤
      π.real {q | corrAnd ρ q.1 q.2 < z} := by
    rw [corrAndUnknownStrictLower_def]
    by_cases hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ corrAnd ρHi p.1 p.2 < z}
    · exact ciSup_le hlow_mem_lt
    · have : IsEmpty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd ρHi p.1 p.2 < z} := not_nonempty_iff.mp hne
      rw [Real.iSup_of_isEmpty]; exact measureReal_nonneg
  refine ⟨⟨hlow_le, ?_⟩, ⟨hlow_lt, ?_⟩⟩
  · rw [corrAndUnknownUpper_def]
    split_ifs with hz1
    · exact prob_real_le_one
    · have hzlt : z < 1 := lt_of_not_ge hz1
      have hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          z < corrAnd ρLo p.1 p.2} :=
        ⟨⟨(1, 1), ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by
          rwa [corrAnd_one_left _ ⟨zero_le_one, le_rfl⟩]⟩⟩
      refine le_ciInf fun ⟨⟨x, y⟩, hx, hy, hz⟩ ↦ le_min ?_ prob_real_le_one
      have hsub : {q : ℝ × ℝ | corrAnd ρ q.1 q.2 ≤ z} ∩
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ⊆
          (Set.Iio x ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio y) := by
        rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
        by_contra hnot
        simp only [Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true, true_and,
          not_or, not_lt] at hnot
        have hcm := corrAnd_mono_all hρ.1 hx ha hnot.1 hy hb hnot.2
        dsimp only [Set.mem_ofPred_eq] at hab hz hcm
        linarith
      have h1 : π.real {q : ℝ × ℝ | corrAnd ρ q.1 q.2 ≤ z} ≤
          μ.real (Set.Iio x) + ν.real (Set.Iio y) := by
        have haeq : {q : ℝ × ℝ | corrAnd ρ q.1 q.2 ≤ z} =ᵐ[π]
            ({q : ℝ × ℝ | corrAnd ρ q.1 q.2 ≤ z} ∩
              (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
          filter_upwards [hae_mem] with q hq
          exact ⟨fun h ↦ ⟨h, hq⟩, And.left⟩
        calc π.real {q | corrAnd ρ q.1 q.2 ≤ z}
            = π.real ({q | corrAnd ρ q.1 q.2 ≤ z} ∩
                (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := measureReal_congr haeq
          _ ≤ π.real ((Set.Iio x ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio y)) :=
              measureReal_mono hsub
          _ ≤ π.real (Set.Iio x ×ˢ Set.univ) + π.real (Set.univ ×ˢ Set.Iio y) :=
              measureReal_union_le _ _
          _ = μ.real (Set.Iio x) + ν.real (Set.Iio y) := by
              rw [show (Set.Iio x ×ˢ (Set.univ : Set ℝ)) = Prod.fst ⁻¹' Set.Iio x by
                  ext ⟨a, b⟩; simp,
                show ((Set.univ : Set ℝ) ×ˢ Set.Iio y) = Prod.snd ⁻¹' Set.Iio y by
                  ext ⟨a, b⟩; simp,
                ← map_measureReal_apply measurable_fst measurableSet_Iio,
                ← map_measureReal_apply measurable_snd measurableSet_Iio,
                ← Measure.fst, ← Measure.snd, hπ.fst_eq, hπ.snd_eq]
      have hμ_left : μ.real (Set.Iio x) ≤ unitCdfLeft X.upper x := by
        rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]
        intro x' hx'
        exact (hμ x').2.trans (le_unitCdfLeft_of_lt hX_hi hx')
      have hν_left : ν.real (Set.Iio y) ≤ unitCdfLeft Y.upper y := by
        rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]
        intro y' hy'
        exact (hν y').2.trans (le_unitCdfLeft_of_lt hY_hi hy')
      linarith
  · rw [corrAndUnknownStrictUpper_def]
    split_ifs with hz1
    · exact prob_real_le_one
    · have hzle : z ≤ 1 := le_of_not_gt hz1
      have hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          z ≤ corrAnd ρLo p.1 p.2} :=
        ⟨⟨(1, 1), ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by
          rwa [corrAnd_one_left _ ⟨zero_le_one, le_rfl⟩]⟩⟩
      refine le_ciInf fun ⟨⟨x, y⟩, hx, hy, hz⟩ ↦ le_min ?_ prob_real_le_one
      have hsub : {q : ℝ × ℝ | corrAnd ρ q.1 q.2 < z} ∩
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ⊆
          (Set.Iio x ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio y) := by
        rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
        by_contra hnot
        simp only [Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true, true_and,
          not_or, not_lt] at hnot
        have hcm := corrAnd_mono_all hρ.1 hx ha hnot.1 hy hb hnot.2
        dsimp only [Set.mem_ofPred_eq] at hab hz hcm
        linarith
      have h1 : π.real {q : ℝ × ℝ | corrAnd ρ q.1 q.2 < z} ≤
          μ.real (Set.Iio x) + ν.real (Set.Iio y) := by
        have haeq : {q : ℝ × ℝ | corrAnd ρ q.1 q.2 < z} =ᵐ[π]
            ({q : ℝ × ℝ | corrAnd ρ q.1 q.2 < z} ∩
              (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
          filter_upwards [hae_mem] with q hq
          exact ⟨fun h ↦ ⟨h, hq⟩, And.left⟩
        calc π.real {q | corrAnd ρ q.1 q.2 < z}
            = π.real ({q | corrAnd ρ q.1 q.2 < z} ∩
                (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := measureReal_congr haeq
          _ ≤ π.real ((Set.Iio x ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio y)) :=
              measureReal_mono hsub
          _ ≤ π.real (Set.Iio x ×ˢ Set.univ) + π.real (Set.univ ×ˢ Set.Iio y) :=
              measureReal_union_le _ _
          _ = μ.real (Set.Iio x) + ν.real (Set.Iio y) := by
              rw [show (Set.Iio x ×ˢ (Set.univ : Set ℝ)) = Prod.fst ⁻¹' Set.Iio x by
                  ext ⟨a, b⟩; simp,
                show ((Set.univ : Set ℝ) ×ˢ Set.Iio y) = Prod.snd ⁻¹' Set.Iio y by
                  ext ⟨a, b⟩; simp,
                ← map_measureReal_apply measurable_fst measurableSet_Iio,
                ← map_measureReal_apply measurable_snd measurableSet_Iio,
                ← Measure.fst, ← Measure.snd, hπ.fst_eq, hπ.snd_eq]
      have hμ_iio : μ.real (Set.Iio x) ≤ X.upper x :=
        (measureReal_mono Set.Iio_subset_Iic_self).trans (by rw [← cdf_eq_real]; exact (hμ x).2)
      have hν_iio : ν.real (Set.Iio y) ≤ Y.upper y :=
        (measureReal_mono Set.Iio_subset_Iic_self).trans (by rw [← cdf_eq_real]; exact (hν y).2)
      linarith

/-! ### 3. Makarov Best-Possibility / Sharpness (Section 4.1) -/

private lemma measurable_corrAnd_eval (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2) :=
  (continuous_corrAnd ρ).measurable

private def makarovReflect (u t : ℝ) : ℝ := if t < u then u - t else 1 + u - t

private lemma measurable_makarovReflect (u : ℝ) : Measurable (makarovReflect u) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.sub measurable_id) (measurable_const.sub measurable_id)

private lemma measurePreserving_makarovReflect {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (makarovReflect u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ⟨measurable_makarovReflect u, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_makarovReflect u) hs,
    Measure.restrict_apply ((measurable_makarovReflect u) hs), Measure.restrict_apply hs]
  have hpart : (makarovReflect u ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) =
      ((fun t ↦ -t + u) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) u)) ∪
      ((makarovReflect u ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) ∪
      ((fun t ↦ -t + (1 + u)) ⁻¹' (s ∩ Set.Ioo u 1)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_union,
      Set.mem_singleton_iff, makarovReflect]
    constructor
    · rintro ⟨ht, ht0, ht1⟩
      rcases lt_trichotomy t u with htu | rfl | htu
      · left; left
        rw [ite_eq_left htu] at ht
        exact ⟨by simpa [sub_eq_add_neg, add_comm] using ht, by linarith, by linarith⟩
      · left; right; refine ⟨⟨?_, ht0, ht1⟩, rfl⟩
        simpa [lt_irrefl t] using ht
      · right
        rw [ite_eq_right (not_lt.mpr htu.le)] at ht
        exact ⟨by simpa [sub_eq_add_neg, add_comm] using ht, by linarith, by linarith⟩
    · rintro ((⟨hs', ha, hb⟩ | ⟨hmem, rfl⟩) | ⟨hs', ha, hb⟩)
      · have htu : t < u := by linarith
        refine ⟨?_, by linarith, by linarith [hu.2]⟩
        rw [ite_eq_left htu]
        simpa [sub_eq_add_neg, add_comm] using hs'
      · exact hmem
      · have htu : ¬ (t < u) := by linarith
        refine ⟨?_, by linarith [hu.1], by linarith⟩
        rw [ite_eq_right htu]
        simpa [sub_eq_add_neg, add_comm] using hs'
  have hpart_s : s ∩ Set.Ioo (0 : ℝ) 1 =
      (s ∩ Set.Ioo (0 : ℝ) u) ∪ ((s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) ∪ (s ∩ Set.Ioo u 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hst, ht0, ht1⟩
      rcases lt_trichotomy t u with htu | rfl | htu
      · exact Or.inl (Or.inl ⟨hst, ht0, htu⟩)
      · exact Or.inl (Or.inr ⟨⟨hst, ht0, ht1⟩, rfl⟩)
      · exact Or.inr ⟨hst, htu, ht1⟩
    · rintro ((⟨hst, ht0, htu⟩ | ⟨hmem, rfl⟩) | ⟨hst, htu, ht1⟩)
      · exact ⟨hst, ht0, htu.trans_le hu.2⟩
      · exact hmem
      · exact ⟨hst, hu.1.trans_lt htu, ht1⟩
  have hm1 : volume ((fun t : ℝ ↦ -t + u) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) u)) =
      volume (s ∩ Set.Ioo (0 : ℝ) u) := by
    have h := TauCeti.map_volume_mul_add (c := (-1 : ℝ)) (by norm_num) u
    have hf : (fun t : ℝ ↦ (-1 : ℝ) * t + u) = fun t ↦ -t + u := by ext t; ring
    rw [hf, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] at h
    have hmeas : Measurable (fun t : ℝ ↦ -t + u) := measurable_id.neg.add_const u
    rw [← Measure.map_apply hmeas (hs.inter measurableSet_Ioo), h]
  have hm2 : volume ((fun t : ℝ ↦ -t + (1 + u)) ⁻¹' (s ∩ Set.Ioo u 1)) =
      volume (s ∩ Set.Ioo u 1) := by
    have h := TauCeti.map_volume_mul_add (c := (-1 : ℝ)) (by norm_num) (1 + u)
    have hf : (fun t : ℝ ↦ (-1 : ℝ) * t + (1 + u)) = fun t ↦ -t + (1 + u) := by ext t; ring
    rw [hf, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] at h
    have hmeas : Measurable (fun t : ℝ ↦ -t + (1 + u)) := measurable_id.neg.add_const (1 + u)
    rw [← Measure.map_apply hmeas (hs.inter measurableSet_Ioo), h]
  have hzero1 : volume ((makarovReflect u ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  have hzero2 : volume ((s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  have hdisj1 : Disjoint
      (((fun t ↦ -t + u) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) u)) ∪
        ((makarovReflect u ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}))
      ((fun t ↦ -t + (1 + u)) ⁻¹' (s ∩ Set.Ioo u 1)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_Ioo,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨(⟨_, h1, h2⟩ | ⟨_, rfl⟩), ⟨_, h3, h4⟩⟩ <;> linarith
  have hdisj1' : Disjoint ((fun t ↦ -t + u) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) u))
      ((makarovReflect u ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1, h2⟩, ⟨_, rfl⟩⟩; linarith
  have hdisj2 : Disjoint ((s ∩ Set.Ioo (0 : ℝ) u) ∪ ((s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}))
      (s ∩ Set.Ioo u 1) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨(⟨_, h1, h2⟩ | ⟨_, rfl⟩), ⟨_, h3, h4⟩⟩ <;> linarith
  have hdisj2' : Disjoint (s ∩ Set.Ioo (0 : ℝ) u) ((s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, h1, h2⟩, ⟨_, rfl⟩⟩; linarith
  have hm_a : MeasurableSet ((fun t : ℝ ↦ -t + (1 + u)) ⁻¹' (s ∩ Set.Ioo u 1)) :=
    (hs.inter measurableSet_Ioo).preimage (measurable_id.neg.add_const (1 + u))
  have hm_b : MeasurableSet ((makarovReflect u ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1) ∩ {u}) :=
    (((measurable_makarovReflect u hs).inter measurableSet_Ioo)).inter (MeasurableSet.singleton u)
  rw [hpart, hpart_s, measure_union hdisj1 hm_a, measure_union hdisj1' hm_b,
    measure_union hdisj2 (hs.inter measurableSet_Ioo),
    measure_union hdisj2' ((hs.inter measurableSet_Ioo).inter (MeasurableSet.singleton u)),
    hm1, hm2, hzero1, hzero2, add_zero]

private def makarovCoupling (μ ν : Measure ℝ) (u : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun t ↦ (μ.quantile t, ν.quantile (makarovReflect u t))

private lemma isCoupling_makarovCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsCoupling (makarovCoupling μ ν u) μ ν := by
  have hm : Measurable (fun t ↦ (μ.quantile t, ν.quantile (makarovReflect u t))) :=
    μ.measurable_quantile.prodMk (ν.measurable_quantile.comp (measurable_makarovReflect u))
  have hprob_vol : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (makarovCoupling μ ν u) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, makarovCoupling, Measure.map_map measurable_fst hm]
    exact Measure.map_quantile_volume_Ioo μ
  · rw [Measure.snd, makarovCoupling, Measure.map_map measurable_snd hm]
    have hcomp : (Prod.snd ∘ fun t ↦ (μ.quantile t, ν.quantile (makarovReflect u t))) =
        ν.quantile ∘ makarovReflect u := rfl
    rw [hcomp, ← Measure.map_map ν.measurable_quantile (measurable_makarovReflect u),
      (measurePreserving_makarovReflect hu).map_eq]
    exact Measure.map_quantile_volume_Ioo ν

/-- **Makarov Best-Possibility / Sharpness** (`samplepaper.tex:398`):
for any unit-interval p-boxes `X, Y`, `ρLo ≤ ρHi`, threshold `z : ℝ`, and `ε > 0`, the interval
bounds satisfy `corrAndUnknownLower X Y ρHi z ≤ corrAndUnknownUpper X Y ρLo z` and there exist
valid couplings `π_lo` (with marginals `(X.lower, Y.lower)` at `ρHi`) and `π_hi` (with marginals
`(X.upper, Y.upper)` at `ρLo`) realizing probabilities within `ε` of `corrAndUnknownLower` and
`corrAndUnknownUpper`. -/
theorem corrAndUnknown_best_possible {X Y : ProbBox} (hX : IsUnitProbBox X) (hY : IsUnitProbBox Y)
    {ρLo ρHi : ℝ} (hρ : ρLo ≤ ρHi) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μLo := measureOfUnitCdf X.lower
    let νLo := measureOfUnitCdf Y.lower
    let μHi := measureOfUnitCdf X.upper
    let νHi := measureOfUnitCdf Y.upper
    corrAndUnknownLower X Y ρHi z ≤ corrAndUnknownUpper X Y ρLo z ∧
    (∃ πLo : Measure (ℝ × ℝ), IsProbabilityMeasure πLo ∧ TauCeti.IsCoupling πLo μLo νLo ∧
      πLo.real {p : ℝ × ℝ | corrAnd ρHi p.1 p.2 ≤ z} ≤ corrAndUnknownLower X Y ρHi z + ε) ∧
    (∃ πHi : Measure (ℝ × ℝ), IsProbabilityMeasure πHi ∧ TauCeti.IsCoupling πHi μHi νHi ∧
      corrAndUnknownUpper X Y ρLo z - ε ≤ πHi.real {p : ℝ × ℝ | corrAnd ρLo p.1 p.2 ≤ z}) := by
  intro μLo νLo μHi νHi
  have ⟨hX_box, hX_lo, hX_hi⟩ := (isUnitProbBox_def X).mp hX
  have ⟨hY_box, hY_lo, hY_hi⟩ := (isUnitProbBox_def Y).mp hY
  have : IsProbabilityMeasure μLo := isProbabilityMeasure_measureOfUnitCdf hX_lo
  have : IsProbabilityMeasure νLo := isProbabilityMeasure_measureOfUnitCdf hY_lo
  have : IsProbabilityMeasure μHi := isProbabilityMeasure_measureOfUnitCdf hX_hi
  have : IsProbabilityMeasure νHi := isProbabilityMeasure_measureOfUnitCdf hY_hi
  have hμLo := ae_mem_Icc_measureOfUnitCdf hX_lo
  have hνLo := ae_mem_Icc_measureOfUnitCdf hY_lo
  have hμHi := ae_mem_Icc_measureOfUnitCdf hX_hi
  have hνHi := ae_mem_Icc_measureOfUnitCdf hY_hi
  have hprob_vol : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have h_order : corrAndUnknownLower X Y ρHi z ≤ corrAndUnknownUpper X Y ρLo z := by
    have hμ_enc : ∀ x, X.lower x ≤ cdf μLo x ∧ cdf μLo x ≤ X.upper x := fun x ↦ by
      rw [cdf_measureOfUnitCdf hX_lo]; exact ⟨le_rfl, hX_box.lower_le_upper x⟩
    have hν_enc : ∀ y, Y.lower y ≤ cdf νLo y ∧ cdf νLo y ≤ Y.upper y := fun y ↦ by
      rw [cdf_measureOfUnitCdf hY_lo]; exact ⟨le_rfl, hY_box.lower_le_upper y⟩
    have hs := corrAndUnknown_sound hX hY hμ_enc hν_enc (π := μLo.prod νLo)
      ⟨Measure.fst_prod, Measure.snd_prod⟩ ⟨le_rfl, hρ⟩ z
    exact hs.1.1.trans hs.1.2
  refine ⟨h_order, ?_, ?_⟩
  · set L := corrAndUnknownLower X Y ρHi z
    have hL_nn : 0 ≤ L := by
      rw [show L = corrAndUnknownLower X Y ρHi z from rfl, corrAndUnknownLower_def]
      by_cases hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ corrAnd ρHi p.1 p.2 ≤ z}
      · obtain ⟨p⟩ := hne
        have hbdd : BddAbove (Set.range fun q : {q : ℝ × ℝ // q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
            q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ corrAnd ρHi q.1 q.2 ≤ z} ↦
            frechetW (X.lower q.1.1) (Y.lower q.1.2)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact (frechetW_mem_Icc (hX_lo.mem_Icc _) (hY_lo.mem_Icc _)).2
        exact ((frechetW_mem_Icc (hX_lo.mem_Icc _) (hY_lo.mem_Icc _)).1).trans
          (le_ciSup hbdd p)
      · have : IsEmpty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
            p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ corrAnd ρHi p.1 p.2 ≤ z} := not_nonempty_iff.mp hne
        rw [Real.iSup_of_isEmpty]
    let L' := min 1 (L + ε)
    have hL'_mem : L' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    let πLo := makarovCoupling μLo νLo L'
    have hmap : Measurable (fun t ↦ (μLo.quantile t, νLo.quantile (makarovReflect L' t))) :=
      μLo.measurable_quantile.prodMk (νLo.measurable_quantile.comp (measurable_makarovReflect L'))
    have : IsProbabilityMeasure πLo :=
      (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
    refine ⟨πLo, inferInstance, isCoupling_makarovCoupling μLo νLo hL'_mem, ?_⟩
    by_cases hL1 : 1 ≤ L + ε
    · exact prob_real_le_one.trans hL1
    · have hL_lt : L < 1 := by linarith
      have hL'_eq : L' = L + ε := min_eq_right (le_of_not_ge hL1)
      have hgt : ∀ t ∈ Set.Ioo L' 1,
          z < corrAnd ρHi (μLo.quantile t) (νLo.quantile (makarovReflect L' t)) := by
        intro t ht
        have ht_ge : ¬ t < L' := not_lt.mpr ht.1.le
        have hrefl : makarovReflect L' t = 1 + L' - t := ite_eq_right ht_ge
        have hrefl_mem : makarovReflect L' t ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [hrefl]; exact ⟨by linarith [hL'_mem.1, ht.2], by linarith [ht.1]⟩
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hL'_mem.1.trans_lt ht.1, ht.2⟩
        have hx : μLo.quantile t ∈ Set.Icc (0 : ℝ) 1 :=
          ordConnected_Icc.quantile_mem hμLo ht01.1 ht01.2
        have hy : νLo.quantile (makarovReflect L' t) ∈ Set.Icc (0 : ℝ) 1 :=
          ordConnected_Icc.quantile_mem hνLo hrefl_mem.1 hrefl_mem.2
        by_contra hle
        rw [not_lt] at hle
        have hbdd : BddAbove (Set.range fun q : {q : ℝ × ℝ // q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
            q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ corrAnd ρHi q.1 q.2 ≤ z} ↦
            frechetW (X.lower q.1.1) (Y.lower q.1.2)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact (frechetW_mem_Icc (hX_lo.mem_Icc _) (hY_lo.mem_Icc _)).2
        have hsup := le_ciSup hbdd ⟨(μLo.quantile t, νLo.quantile (makarovReflect L' t)),
          hx, hy, hle⟩
        change frechetW (X.lower (μLo.quantile t)) (Y.lower (νLo.quantile (makarovReflect L' t))) ≤
          L at hsup
        have hq1 : t ≤ X.lower (μLo.quantile t) := by
          rw [← cdf_measureOfUnitCdf hX_lo]
          exact Measure.le_cdf_quantile μLo ht01.2
        have hq2 : makarovReflect L' t ≤ Y.lower (νLo.quantile (makarovReflect L' t)) := by
          rw [← cdf_measureOfUnitCdf hY_lo]
          exact Measure.le_cdf_quantile νLo hrefl_mem.2
        have hW_ge : L' ≤ frechetW (X.lower (μLo.quantile t))
            (Y.lower (νLo.quantile (makarovReflect L' t))) := by
          rw [frechetW_def]
          refine le_trans ?_ (le_max_left _ 0)
          linarith [hrefl]
        linarith
      have hs : MeasurableSet {p : ℝ × ℝ | corrAnd ρHi p.1 p.2 ≤ z} :=
        measurableSet_le (measurable_corrAnd_eval ρHi) measurable_const
      rw [show πLo.real {p | corrAnd ρHi p.1 p.2 ≤ z} =
          (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
            {t | corrAnd ρHi (μLo.quantile t) (νLo.quantile (makarovReflect L' t)) ≤ z} from
        map_measureReal_apply hmap hs]
      have hsub : {t : ℝ | corrAnd ρHi (μLo.quantile t) (νLo.quantile (makarovReflect L' t)) ≤ z} ∩
          Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 L' := by
        intro t ⟨htz, ht0, ht1⟩
        refine ⟨ht0, ?_⟩
        by_contra hlt
        exact (not_le_of_gt (hgt t ⟨not_le.mp hlt, ht1⟩)) htz
      calc (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
            {t | corrAnd ρHi (μLo.quantile t) (νLo.quantile (makarovReflect L' t)) ≤ z}
          = volume.real ({t | corrAnd ρHi (μLo.quantile t)
              (νLo.quantile (makarovReflect L' t)) ≤ z} ∩ Set.Ioo (0 : ℝ) 1) := by
            have hms : MeasurableSet
                {t | corrAnd ρHi (μLo.quantile t) (νLo.quantile (makarovReflect L' t)) ≤ z} :=
              hmap hs
            simp only [measureReal_def, Measure.restrict_apply hms]
        _ ≤ volume.real (Set.Ioc 0 L') :=
            measureReal_mono hsub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        _ = L' := by
            rw [Real.volume_real_Ioc, sub_zero, max_eq_left hL'_mem.1]
        _ = L + ε := hL'_eq
  · set U := corrAndUnknownUpper X Y ρLo z
    by_cases hU_le : U - ε ≤ 0
    · refine ⟨μHi.prod νHi, inferInstance, ⟨Measure.fst_prod, Measure.snd_prod⟩,
        hU_le.trans measureReal_nonneg⟩
    · have hU_pos : 0 < U - ε := lt_of_not_ge hU_le
      by_cases hz1 : 1 ≤ z
      · have hU1 : U = 1 := by simp only [U, corrAndUnknownUpper_def, ite_eq_left hz1]
        have hae_one : ∀ᵐ p ∂(μHi.prod νHi), corrAnd ρLo p.1 p.2 ≤ z := by
          have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μHi.prod νHi), p.1 ∈ Set.Icc (0 : ℝ) 1 := by
            refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp ?_
            change ∀ᵐ x ∂(μHi.prod νHi).fst, x ∈ Set.Icc (0 : ℝ) 1
            rw [Measure.fst_prod]; exact hμHi
          have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μHi.prod νHi), p.2 ∈ Set.Icc (0 : ℝ) 1 := by
            refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mp ?_
            change ∀ᵐ x ∂(μHi.prod νHi).snd, x ∈ Set.Icc (0 : ℝ) 1
            rw [Measure.snd_prod]; exact hνHi
          filter_upwards [hae1, hae2] with p hp1 hp2
          exact (corrAnd_mem_Icc ρLo hp1 hp2).2.trans hz1
        have hp1 : (μHi.prod νHi).real {p | corrAnd ρLo p.1 p.2 ≤ z} = 1 :=
          (measureReal_congr (ae_eq_univ.mpr hae_one)).trans probReal_univ
        refine ⟨μHi.prod νHi, inferInstance, ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
        rw [hp1, hU1]; linarith
      · have hzlt : z < 1 := lt_of_not_ge hz1
        have hU_le_1 : U ≤ 1 := by
          simp only [U, corrAndUnknownUpper_def, ite_eq_right hz1]
          refine ciInf_le_of_le ?_ ⟨(1, 1), ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by
            rwa [corrAnd_one_left _ ⟨zero_le_one, le_rfl⟩]⟩ (min_le_right _ 1)
          refine ⟨0, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact le_min (add_nonneg (unitCdfLeft_mem_Icc hX_hi _).1
            (unitCdfLeft_mem_Icc hY_hi _).1) zero_le_one
        let U' := U - ε
        have hU'_mem : U' ∈ Set.Icc (0 : ℝ) 1 := ⟨hU_pos.le, by linarith⟩
        let πHi := makarovCoupling μHi νHi U'
        have hmap : Measurable (fun t ↦ (μHi.quantile t, νHi.quantile (makarovReflect U' t))) :=
          μHi.measurable_quantile.prodMk
            (νHi.measurable_quantile.comp (measurable_makarovReflect U'))
        have : IsProbabilityMeasure πHi :=
          (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
        refine ⟨πHi, inferInstance, isCoupling_makarovCoupling μHi νHi hU'_mem, ?_⟩
        have hle_z : ∀ t ∈ Set.Ioo 0 U',
            corrAnd ρLo (μHi.quantile t) (νHi.quantile (makarovReflect U' t)) ≤ z := by
          intro t ht
          have hrefl : makarovReflect U' t = U' - t := ite_eq_left ht.2
          have hrefl_mem : makarovReflect U' t ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [hrefl]; exact ⟨by linarith [ht.2], by linarith [hU'_mem.2, ht.1]⟩
          have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hU'_mem.2⟩
          have hx : μHi.quantile t ∈ Set.Icc (0 : ℝ) 1 :=
            ordConnected_Icc.quantile_mem hμHi ht01.1 ht01.2
          have hy : νHi.quantile (makarovReflect U' t) ∈ Set.Icc (0 : ℝ) 1 :=
            ordConnected_Icc.quantile_mem hνHi hrefl_mem.1 hrefl_mem.2
          by_contra hgt
          rw [not_le] at hgt
          have hbdd : BddBelow (Set.range fun q : {q : ℝ × ℝ // q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
              q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ z < corrAnd ρLo q.1 q.2} ↦
              frechetDualW (unitCdfLeft X.upper q.1.1) (unitCdfLeft Y.upper q.1.2)) := by
            refine ⟨0, ?_⟩
            rintro _ ⟨q, rfl⟩
            exact le_min (add_nonneg (unitCdfLeft_mem_Icc hX_hi _).1
              (unitCdfLeft_mem_Icc hY_hi _).1) zero_le_one
          have hinf := ciInf_le hbdd ⟨(μHi.quantile t, νHi.quantile (makarovReflect U' t)),
            hx, hy, hgt⟩
          have hU_eq : U = ⨅ q : {q : ℝ × ℝ // q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
              q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ z < corrAnd ρLo q.1 q.2},
              frechetDualW (unitCdfLeft X.upper q.1.1) (unitCdfLeft Y.upper q.1.2) := by
            simp only [U, corrAndUnknownUpper_def, ite_eq_right hz1]
          rw [← hU_eq] at hinf
          have hx_left : unitCdfLeft X.upper (μHi.quantile t) ≤ t := by
            rw [unitCdfLeft_eq_sSup_Iio hX_hi]
            refine csSup_le ⟨X.upper (μHi.quantile t - 1), μHi.quantile t - 1,
              sub_lt_self _ zero_lt_one, rfl⟩ ?_
            rintro _ ⟨x', hx', rfl⟩
            rw [← cdf_measureOfUnitCdf hX_hi]
            have hq := Measure.measureReal_Iio_quantile_le μHi ht01.1
            rw [Measure.measureReal_Iio_le_iff_forall_cdf_le] at hq
            exact hq x' hx'
          have hy_left : unitCdfLeft Y.upper (νHi.quantile (makarovReflect U' t)) ≤
              makarovReflect U' t := by
            rw [unitCdfLeft_eq_sSup_Iio hY_hi]
            refine csSup_le ⟨Y.upper (νHi.quantile (makarovReflect U' t) - 1),
              νHi.quantile (makarovReflect U' t) - 1, sub_lt_self _ zero_lt_one, rfl⟩ ?_
            rintro _ ⟨y', hy', rfl⟩
            rw [← cdf_measureOfUnitCdf hY_hi]
            have hq := Measure.measureReal_Iio_quantile_le νHi hrefl_mem.1
            rw [Measure.measureReal_Iio_le_iff_forall_cdf_le] at hq
            exact hq y' hy'
          have hW_le : frechetDualW (unitCdfLeft X.upper (μHi.quantile t))
              (unitCdfLeft Y.upper (νHi.quantile (makarovReflect U' t))) ≤ U' := by
            rw [frechetDualW_def]
            exact (min_le_left _ 1).trans (by linarith [hrefl])
          linarith
        have hs : MeasurableSet {p : ℝ × ℝ | corrAnd ρLo p.1 p.2 ≤ z} :=
          measurableSet_le (measurable_corrAnd_eval ρLo) measurable_const
        rw [show πHi.real {p | corrAnd ρLo p.1 p.2 ≤ z} =
            (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
              {t | corrAnd ρLo (μHi.quantile t) (νHi.quantile (makarovReflect U' t)) ≤ z} from
          map_measureReal_apply hmap hs]
        have hsub : Set.Ioo 0 U' ⊆
            {t : ℝ | corrAnd ρLo (μHi.quantile t) (νHi.quantile (makarovReflect U' t)) ≤ z} ∩
              Set.Ioo (0 : ℝ) 1 := by
          intro t ht
          exact ⟨hle_z t ht, ⟨ht.1, ht.2.trans_le hU'_mem.2⟩⟩
        calc U - ε = U' := rfl
          _ = volume.real (Set.Ioo 0 U') := by
              rw [Real.volume_real_Ioo, sub_zero, max_eq_left hU'_mem.1]
          _ ≤ volume.real ({t | corrAnd ρLo (μHi.quantile t)
                (νHi.quantile (makarovReflect U' t)) ≤ z} ∩ Set.Ioo (0 : ℝ) 1) :=
              measureReal_mono hsub
                (measure_ne_top_of_subset Set.inter_subset_right
                  (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
                {t | corrAnd ρLo (μHi.quantile t) (νHi.quantile (makarovReflect U' t)) ≤ z} := by
              have hms : MeasurableSet
                  {t | corrAnd ρLo (μHi.quantile t) (νHi.quantile (makarovReflect U' t)) ≤ z} :=
                hmap hs
              simp only [measureReal_def, Measure.restrict_apply hms]

/-! ### 4. Erratum 3 Disproof (Eqs. 9–10, `samplepaper.tex:391-394`) -/

/-- Exact uniform probability box `Uniform[0, 1]`. -/
def unifUnitBox : ProbBox := ⟨cdf unitUniformMeasure, cdf unitUniformMeasure⟩

/-- Definitional unfolding of `unifUnitBox`. -/
theorem unifUnitBox_def :
    unifUnitBox = ⟨cdf unitUniformMeasure, cdf unitUniformMeasure⟩ := by rfl

/-- The uniform probability box `unifUnitBox` is a valid `IsUnitProbBox`. -/
theorem isUnitProbBox_unifUnitBox : IsUnitProbBox unifUnitBox := by
  rw [isUnitProbBox_def]
  exact ⟨⟨isUnitCdf_cdf_unitUniformMeasure.monotone, isUnitCdf_cdf_unitUniformMeasure.monotone,
    fun x ↦ (isUnitCdf_cdf_unitUniformMeasure.mem_Icc x).1, fun _ ↦ le_rfl,
    fun x ↦ (isUnitCdf_cdf_unitUniformMeasure.mem_Icc x).2⟩,
    isUnitCdf_cdf_unitUniformMeasure, isUnitCdf_cdf_unitUniformMeasure⟩

private lemma unitCdfLeft_unif (x : ℝ) :
    unitCdfLeft (cdf unitUniformMeasure) x = max 0 (min x 1) := by
  rw [unitCdfLeft_eq_sSup_Iio isUnitCdf_cdf_unitUniformMeasure]
  apply le_antisymm
  · refine csSup_le ⟨cdf unitUniformMeasure (x - 1), x - 1, sub_lt_self x zero_lt_one, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [cdf_unitUniformMeasure]
    exact max_le (le_max_left _ _) ((min_le_min hy.le le_rfl).trans (le_max_right _ _))
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [min_eq_left (hx0.trans zero_le_one), max_eq_left hx0]
      refine le_csSup ⟨1, fun _ ⟨w, _, hw⟩ ↦ hw ▸ cdf_le_one _ _⟩
        ⟨x - 1, sub_lt_self x zero_lt_one, ?_⟩
      rw [cdf_unitUniformMeasure, min_eq_left (by linarith), max_eq_left (by linarith)]
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [min_eq_left hx1, max_eq_right hx0.le]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set y : ℝ := max 0 (x - ε)
        have hy_lt : y < x := max_lt hx0 (sub_lt_self x hε)
        have hy_le1 : y ≤ 1 := max_le zero_le_one (by linarith)
        have hy_cdf : x - ε ≤ cdf unitUniformMeasure y := by
          rw [cdf_unitUniformMeasure, min_eq_left hy_le1, max_eq_right (le_max_left 0 _)]
          exact le_max_right 0 _
        have hle_sup : cdf unitUniformMeasure y ≤ sSup ((cdf unitUniformMeasure) '' Set.Iio x) :=
          le_csSup ⟨1, fun _ ⟨w, _, hw⟩ ↦ hw ▸ cdf_le_one _ _⟩ ⟨y, hy_lt, rfl⟩
        linarith
      · rw [min_eq_right hx1.le, max_eq_right zero_le_one]
        refine le_csSup ⟨1, fun _ ⟨w, _, hw⟩ ↦ hw ▸ cdf_le_one _ _⟩ ⟨1, hx1, ?_⟩
        rw [cdf_unitUniformMeasure, min_self, max_eq_right zero_le_one]

/-- **Erratum 3 Disproof** (`samplepaper.tex:391-394`, Eqs. 9–10):
1. Even on precise `Uniform[0, 1]` inputs with `ρ = 0` at `z = 1/4`, the paper's `⨅` formula
   (`paperUnknownLower`) returns `0`, strictly below the true lower bound `1/4` (and thus
   violated even by `corrAndUnknownLower` and every coupling).
2. On `Uniform[0, 1]` inputs with `ρ = 0` at `z = 1/16`, the paper's `⨆` formula
   (`paperUnknownUpper`) returns `1`, strictly exceeding the true Makarov upper bound `1/2`
   (which no coupling can exceed).
3. Even after replacing `⨅ ↔ ⨆`, retaining `ρLo` in the lower bound and `ρHi` in the upper bound
   yields `1 > 0` for point-mass `δ_{1/2}` inputs with `ρ = [1/2, 1]` at `z = 2/5`. -/
theorem erratum3_paperUnknown_disproof :
    (paperUnknownLower unifUnitBox unifUnitBox 0 (1 / 4) = 0 ∧
      (1 / 4 : ℝ) ≤ corrAndUnknownLower unifUnitBox unifUnitBox 0 (1 / 4) ∧
      ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π],
        TauCeti.IsCoupling π unitUniformMeasure unitUniformMeasure →
        paperUnknownLower unifUnitBox unifUnitBox 0 (1 / 4) <
          π.real {p : ℝ × ℝ | corrAnd 0 p.1 p.2 ≤ 1 / 4}) ∧
    (paperUnknownUpper unifUnitBox unifUnitBox 0 (1 / 16) = 1 ∧
      corrAndUnknownUpper unifUnitBox unifUnitBox 0 (1 / 16) ≤ 1 / 2 ∧
      ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π],
        TauCeti.IsCoupling π unitUniformMeasure unitUniformMeasure →
        π.real {p : ℝ × ℝ | corrAnd 0 p.1 p.2 ≤ 1 / 16} ≤ 1 / 2) ∧
    (let B : ProbBox := ⟨diracHalfCdf, diracHalfCdf⟩
     corrAndUnknownLower B B (1 / 2) (2 / 5) = 1 ∧ corrAndUnknownUpper B B 1 (2 / 5) = 0) := by
  have hU := isUnitProbBox_unifUnitBox
  have ⟨_, hU_lo, hU_hi⟩ := (isUnitProbBox_def unifUnitBox).mp hU
  have hc0 : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      corrAnd 0 x y = x * y := fun hx hy ↦ corrAnd_zero hx hy
  have hp1_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hp_quarter : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hp_sixteen : (1 / 16 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hp_one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : paperUnknownLower unifUnitBox unifUnitBox 0 (1 / 4) = 0 := by
    rw [paperUnknownLower_def]
    apply le_antisymm
    · refine ciInf_le_of_le ?_
        ⟨(1 / 2, 1 / 2), hp1_mem, hp1_mem, by rw [hc0 hp1_mem hp1_mem]; norm_num⟩ ?_
      · refine ⟨0, ?_⟩
        rintro _ ⟨q, rfl⟩
        exact (frechetW_mem_Icc (hU_lo.mem_Icc _) (hU_lo.mem_Icc _)).1
      · change frechetW (cdf unitUniformMeasure (1 / 2)) (cdf unitUniformMeasure (1 / 2)) ≤ 0
        rw [cdf_unitUniformMeasure, frechetW_def]
        norm_num
    · have hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd 0 p.1 p.2 = 1 / 4} :=
        ⟨⟨(1 / 2, 1 / 2), hp1_mem, hp1_mem, by rw [hc0 hp1_mem hp1_mem]; norm_num⟩⟩
      exact le_ciInf fun q ↦ (frechetW_mem_Icc (hU_lo.mem_Icc _) (hU_lo.mem_Icc _)).1
  have h2 : (1 / 4 : ℝ) ≤ corrAndUnknownLower unifUnitBox unifUnitBox 0 (1 / 4) := by
    rw [corrAndUnknownLower_def]
    refine le_ciSup_of_le ?_
      ⟨(1 / 4, 1), hp_quarter, hp_one, by rw [hc0 hp_quarter hp_one]; norm_num⟩ ?_
    · refine ⟨1, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact (frechetW_mem_Icc (hU_lo.mem_Icc _) (hU_lo.mem_Icc _)).2
    · change 1 / 4 ≤ frechetW (cdf unitUniformMeasure (1 / 4)) (cdf unitUniformMeasure 1)
      rw [cdf_unitUniformMeasure, frechetW_def]
      norm_num
  have h3 : paperUnknownUpper unifUnitBox unifUnitBox 0 (1 / 16) = 1 := by
    rw [paperUnknownUpper_def]
    apply le_antisymm
    · have hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          corrAnd 0 p.1 p.2 = 1 / 16} :=
        ⟨⟨(1 / 16, 1), hp_sixteen, hp_one, by rw [hc0 hp_sixteen hp_one]; norm_num⟩⟩
      exact ciSup_le fun q ↦ min_le_right _ 1
    · refine le_ciSup_of_le ?_
        ⟨(1 / 16, 1), hp_sixteen, hp_one, by rw [hc0 hp_sixteen hp_one]; norm_num⟩ ?_
      · refine ⟨1, ?_⟩
        rintro _ ⟨q, rfl⟩
        exact min_le_right _ 1
      · change 1 ≤ frechetDualW (cdf unitUniformMeasure (1 / 16)) (cdf unitUniformMeasure 1)
        rw [cdf_unitUniformMeasure, frechetDualW_def]
        norm_num
  have h4 : corrAndUnknownUpper unifUnitBox unifUnitBox 0 (1 / 16) ≤ 1 / 2 := by
    rw [corrAndUnknownUpper_def, ite_eq_right (by norm_num)]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (δ / 2) (1 / 4) by positivity)
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < min (δ / 2) (1 / 4) := hn
    have hx_mem : (1 / 4 + t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [ht_lt.trans_le (min_le_right _ _)]⟩
    have hcorr_gt : (1 / 16 : ℝ) < corrAnd 0 (1 / 4 + t) (1 / 4 + t) := by
      rw [hc0 hx_mem hx_mem]; nlinarith
    have hbdd : BddBelow (Set.range fun q : {q : ℝ × ℝ // q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 1 / 16 < corrAnd 0 q.1 q.2} ↦
        frechetDualW (unitCdfLeft unifUnitBox.upper q.1.1)
          (unitCdfLeft unifUnitBox.upper q.1.2)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact le_min (add_nonneg (unitCdfLeft_mem_Icc hU_hi _).1
        (unitCdfLeft_mem_Icc hU_hi _).1) zero_le_one
    refine (ciInf_le hbdd ⟨(1 / 4 + t, 1 / 4 + t), hx_mem, hx_mem, hcorr_gt⟩).trans ?_
    change frechetDualW (unitCdfLeft (cdf unitUniformMeasure) (1 / 4 + t))
        (unitCdfLeft (cdf unitUniformMeasure) (1 / 4 + t)) ≤ 1 / 2 + δ
    rw [unitCdfLeft_unif, frechetDualW_def]
    refine (min_le_left _ 1).trans ?_
    rw [min_eq_left hx_mem.2, max_eq_right hx_mem.1]
    linarith [ht_lt.trans_le (min_le_left _ _)]
  refine ⟨⟨h1, h2, fun π _ hπ ↦ ?_⟩, ⟨h3, h4, fun π _ hπ ↦ ?_⟩, ?_⟩
  · have hs := (corrAndUnknown_sound hU hU (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      hπ (⟨le_rfl, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc 0 0) (1 / 4)).1.1
    linarith
  · have hs := (corrAndUnknown_sound hU hU (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      hπ (⟨le_rfl, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc 0 0) (1 / 16)).1.2
    exact hs.trans h4
  · intro B
    have hB : IsUnitProbBox B := by
      rw [isUnitProbBox_def]
      exact ⟨⟨isUnitCdf_diracHalfCdf.monotone, isUnitCdf_diracHalfCdf.monotone,
        fun x ↦ (isUnitCdf_diracHalfCdf.mem_Icc x).1, fun _ ↦ le_rfl,
        fun x ↦ (isUnitCdf_diracHalfCdf.mem_Icc x).2⟩,
        isUnitCdf_diracHalfCdf, isUnitCdf_diracHalfCdf⟩
    have ⟨_, hB_lo, hB_hi⟩ := (isUnitProbBox_def B).mp hB
    have hval_half : corrAnd (1 / 2) (1 / 2) (1 / 2) = 3 / 8 := by
      have hp : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2) * (1 - 1 / 2) = (1 / 4) ^ 2 := by norm_num
      rw [corrAnd_def, frechetW_def, frechetM_def, lucasModel_def, hp, Real.sqrt_sq (by norm_num)]
      norm_num
    have hlo : corrAndUnknownLower B B (1 / 2) (2 / 5) = 1 := by
      rw [corrAndUnknownLower_def]
      apply le_antisymm
      · have hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
            corrAnd (1 / 2) p.1 p.2 ≤ 2 / 5} :=
          ⟨⟨(1 / 2, 1 / 2), hp1_mem, hp1_mem, by linarith⟩⟩
        exact ciSup_le fun q ↦ (frechetW_mem_Icc (hB_lo.mem_Icc _) (hB_lo.mem_Icc _)).2
      · refine le_ciSup_of_le ?_ ⟨(1 / 2, 1 / 2), hp1_mem, hp1_mem, by linarith⟩ ?_
        · refine ⟨1, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact (frechetW_mem_Icc (hB_lo.mem_Icc _) (hB_lo.mem_Icc _)).2
        · simp [B, diracHalfCdf_def, frechetW_def]
    have hhi : corrAndUnknownUpper B B 1 (2 / 5) = 0 := by
      rw [corrAndUnknownUpper_def, ite_eq_right (by norm_num)]
      apply le_antisymm
      · have hp45 : (9 / 20 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have hcorr_gt : (2 / 5 : ℝ) < corrAnd 1 (9 / 20) (9 / 20) := by
          rw [corrAnd_one hp45 hp45, frechetM_def]; norm_num
        have hbdd : BddBelow (Set.range fun q : {q : ℝ × ℝ // q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
            q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ 2 / 5 < corrAnd 1 q.1 q.2} ↦
            frechetDualW (unitCdfLeft B.upper q.1.1) (unitCdfLeft B.upper q.1.2)) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact le_min (add_nonneg (unitCdfLeft_mem_Icc hB_hi _).1
            (unitCdfLeft_mem_Icc hB_hi _).1) zero_le_one
        refine (ciInf_le hbdd ⟨(9 / 20, 9 / 20), hp45, hp45, hcorr_gt⟩).trans ?_
        have hleft0 : unitCdfLeft B.upper (9 / 20) = 0 := by
          rw [unitCdfLeft_eq_sSup_Iio hB_hi]
          apply le_antisymm
          · refine csSup_le ⟨B.upper (9 / 20 - 1), 9 / 20 - 1, sub_lt_self _ zero_lt_one, rfl⟩ ?_
            rintro _ ⟨x, hx, rfl⟩
            dsimp [B]; rw [diracHalfCdf_def, ite_eq_left (by linarith [Set.mem_Iio.mp hx])]
          · exact le_csSup ⟨1, fun _ ⟨w, _, hw⟩ ↦ hw ▸ (hB_hi.mem_Icc w).2⟩
              ⟨0, by norm_num, by simp [B, diracHalfCdf_def]⟩
        rw [hleft0, frechetDualW_def]; norm_num
      · have hne : Nonempty {p : ℝ × ℝ // p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
            2 / 5 < corrAnd 1 p.1 p.2} :=
          ⟨⟨(1, 1), hp_one, hp_one, by rw [corrAnd_one hp_one hp_one, frechetM_def]; norm_num⟩⟩
        exact le_ciInf fun q ↦ le_min (add_nonneg (unitCdfLeft_mem_Icc hB_hi _).1
          (unitCdfLeft_mem_Icc hB_hi _).1) zero_le_one
    exact ⟨hlo, hhi⟩

end Papers.arxiv_2207_10583

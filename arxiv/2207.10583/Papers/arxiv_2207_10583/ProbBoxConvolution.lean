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

public import PaperLib.Probability.ConvexOrder.CopulaCoupling
public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Statistics.ClopperPearson.Basic
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Papers.arxiv_2207_10583.IntervalOperations
public import TauCeti.Probability.Distributions.Binomial.Cdf

import Mathlib.Tactic

/-!
# Probability Box Convolutions, Binomial c-Boxes, and Two-Level Dependence (Section 4)

Formalizes Section 4 and Section 4.1 of Miralles-Dolz, Gray, Patelli, and Ferson
(arXiv:2207.10583):
* Unit-interval probability boxes (`IsUnitProbBox`) and canonical realizing measures
  (`measureOfUnitCdf`).
* Binomial K-out-of-N confidence boxes `knCBox k n` (Ferson et al. 2014) constructed from
  `TauCeti.regularizedIncompleteBeta`, proving `IsUnitProbBox` and Clopper–Pearson quantile
  duality (`clopperPearson_knCBox_duality`).
* Lebesgue–Stieltjes copula-coupled `corrAnd` p-box convolution (`corrAndCdf`, `corrAndPBox`)
  with upper-level copula `C_XY`, **Erratum 2** (`erratum2_paperPBox_disproof`,
  `samplepaper.tex:331-334`, Eqs. 7–8), and the sharp repaired theorem (`corrAndPBox_repaired`).
* Unknown upper-level dependence bounds using `W` and `W^d` (`corrAndUnknownLower`,
  `corrAndUnknownUpper`), **Erratum 3** (`erratum3_paperUnknown_disproof`,
  `samplepaper.tex:391-394`, Eqs. 9–10), general soundness (`corrAndUnknown_sound`), and
  Makarov best-possibility / sharpness (`corrAndUnknown_best_possible`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2207_10583

/-! ### 1. Unit-Interval Probability Boxes and Realizing Measures -/

/-- A probability box whose range/support is restricted to `[0, 1]`, i.e., a valid `ProbBox`
whose lower and upper bounding functions are unit-interval CDFs (`IsUnitCdf`). -/
def IsUnitProbBox (B : ProbBox) : Prop :=
  IsProbBox B ∧ IsUnitCdf B.lower ∧ IsUnitCdf B.upper

/-- Definitional unfolding of `IsUnitProbBox`. -/
theorem isUnitProbBox_def (B : ProbBox) :
    IsUnitProbBox B ↔ IsProbBox B ∧ IsUnitCdf B.lower ∧ IsUnitCdf B.upper := by rfl

private lemma measurable_unitQuantile_of_isUnitCdf {F : ℝ → ℝ} (hF : IsUnitCdf F) :
    Measurable (unitQuantile F) :=
  (measurable_unitQuantile_uncurry (fun _ : Unit ↦ hF)
    (fun _ ↦ measurable_const)).comp
    ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id)

/-- Canonical probability measure on `[0, 1]` whose CDF equals a given `IsUnitCdf` function `F`. -/
def measureOfUnitCdf (F : ℝ → ℝ) : Measure ℝ :=
  unitUniformMeasure.map (unitQuantile F)

/-- Definitional unfolding of `measureOfUnitCdf`. -/
theorem measureOfUnitCdf_def (F : ℝ → ℝ) :
    measureOfUnitCdf F = unitUniformMeasure.map (unitQuantile F) := by rfl

/-- `measureOfUnitCdf F` is a probability measure whenever `IsUnitCdf F`. -/
theorem isProbabilityMeasure_measureOfUnitCdf {F : ℝ → ℝ} (hF : IsUnitCdf F) :
    IsProbabilityMeasure (measureOfUnitCdf F) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_unitQuantile_of_isUnitCdf hF).aemeasurable).mpr inferInstance

/-- `measureOfUnitCdf F` is supported almost everywhere on `[0, 1]`. -/
theorem ae_mem_Icc_measureOfUnitCdf {F : ℝ → ℝ} (hF : IsUnitCdf F) :
    ∀ᵐ x ∂(measureOfUnitCdf F), x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [measureOfUnitCdf_def]
  exact (ae_map_iff (measurable_unitQuantile_of_isUnitCdf hF).aemeasurable
    measurableSet_Icc).mpr (ae_of_all _ fun t ↦ unitQuantile_mem_Icc hF t)

/-- The CDF of `measureOfUnitCdf F` equals `F` everywhere on `ℝ`. -/
theorem cdf_measureOfUnitCdf {F : ℝ → ℝ} (hF : IsUnitCdf F) (x : ℝ) :
    cdf (measureOfUnitCdf F) x = F x := by
  have : IsProbabilityMeasure (measureOfUnitCdf F) := isProbabilityMeasure_measureOfUnitCdf hF
  rw [measureOfUnitCdf_def,
    Measure.cdf_map _ _ (measurable_unitQuantile_of_isUnitCdf hF).aemeasurable]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [hF.eq_zero_of_lt_zero hx0]
    have hem : unitQuantile F ⁻¹' Set.Iic x = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx0.trans_le (unitQuantile_mem_Icc hF t).1
    rw [hem, measureReal_empty]
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [hF.eq_one_of_one_le hx1]
      have huniv : unitQuantile F ⁻¹' Set.Iic x = Set.univ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (unitQuantile_mem_Icc hF t).2.trans hx1
      rw [huniv, probReal_univ]
    · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
      have hae : unitQuantile F ⁻¹' Set.Iic x =ᵐ[unitUniformMeasure] Set.Iic (F x) := by
        filter_upwards [ae_mem_Icc_unitUniformMeasure] with t ht
        simp only [Set.mem_preimage, Set.mem_Iic]
        exact unitQuantile_le_iff hF ht.2 hx01
      rw [measureReal_congr hae, measureReal_Iic_unitUniformMeasure_of_mem_Icc (hF.mem_Icc x)]

/-- Any probability measure `μ` with `cdf μ x = 0` for `x < 0` and `cdf μ x = 1` for `1 ≤ x`
is supported almost everywhere on `[0, 1]`. -/
theorem ae_mem_Icc_of_cdf_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : ∀ x < 0, cdf μ x = 0) (h1 : ∀ x ≥ 1, cdf μ x = 1) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ x ∈ Set.Icc (0 : ℝ) 1} ⊆ Set.Iio 0 ∪ Set.Ioi 1 := by
    intro x hx
    simp only [Set.mem_Icc, not_and, not_le] at hx
    rcases lt_or_ge x 0 with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (hx hge)
  have hIio : μ (Set.Iio 0) = 0 := by
    have heq : Set.Iio (0 : ℝ) = ⋃ n : ℕ, Set.Iic (-((1 : ℝ) / ((n : ℝ) + 1))) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    refine measure_iUnion_null fun n ↦ ?_
    have hm : μ (Set.Iic (-((1 : ℝ) / ((n : ℝ) + 1)))) =
        ENNReal.ofReal (cdf μ (-((1 : ℝ) / ((n : ℝ) + 1)))) := by
      rw [cdf_eq_real, ofReal_measureReal]
    have hneg : -((1 : ℝ) / ((n : ℝ) + 1)) < 0 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hm, h0 _ hneg, ENNReal.ofReal_zero]
  have hIoi : μ (Set.Ioi 1) = 0 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _)]
    have hm : μ (Set.Iic 1) = ENNReal.ofReal (cdf μ 1) := by
      rw [cdf_eq_real, ofReal_measureReal]
    rw [hm, h1 1 le_rfl, ENNReal.ofReal_one, measure_univ, tsub_self]
  exact measure_mono_null hsub (measure_union_null hIio hIoi)

/-- Any probability measure enclosed by a `IsUnitProbBox` is supported a.e. on `[0, 1]`. -/
theorem ae_mem_Icc_of_probBox {B : ProbBox} (hB : IsUnitProbBox B)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (henc : ∀ x, B.lower x ≤ cdf μ x ∧ cdf μ x ≤ B.upper x) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ae_mem_Icc_of_cdf_bounds (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact le_antisymm ((henc x).2.trans (hB.2.2.eq_zero_of_lt_zero hx).le) (cdf_nonneg μ x)
  · exact le_antisymm (cdf_le_one μ x) ((hB.2.1.eq_one_of_one_le hx).ge.trans (henc x).1)

/-! ### 2. Binomial K-out-of-N Confidence Boxes (`knCBox`, Ferson et al. 2014) -/

/-- The binomial K-out-of-N confidence box `KN(k, n)` (Ferson et al. 2014, Section 4 & Table 3).
Its lower CDF on `[0, 1)` is `P(Bin(n, p) ≥ k + 1) = I_p(k + 1, n - k)` and its upper CDF on
`[0, 1)` is `P(Bin(n, p) ≥ k) = I_p(k, n - k + 1)`, clamped to `0` on `(-∞, 0)` and `1` on
`[1, ∞)`. -/
def knCBox (k n : ℕ) : ProbBox where
  lower p :=
    if p < 0 then 0
    else if 1 ≤ p then 1
    else TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) p
  upper p :=
    if p < 0 then 0
    else if 1 ≤ p then 1
    else TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) p

/-- Definitional unfolding of `(knCBox k n).lower`. -/
theorem knCBox_lower_def (k n : ℕ) (p : ℝ) :
    (knCBox k n).lower p =
      if p < 0 then 0
      else if 1 ≤ p then 1
      else TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) p := by rfl

/-- Definitional unfolding of `(knCBox k n).upper`. -/
theorem knCBox_upper_def (k n : ℕ) (p : ℝ) :
    (knCBox k n).upper p =
      if p < 0 then 0
      else if 1 ≤ p then 1
      else TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) p := by rfl

/-- Exact binomial tail expression for `(knCBox k n).lower` on `[0, 1)`. -/
theorem knCBox_lower_eq_binomial {k n : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) :
    (knCBox k n).lower p = Bin(n, p).real {j : ℕ | k + 1 ≤ j} := by
  rw [knCBox_lower_def, ite_eq_right (not_lt.mpr (unitInterval.nonneg p)),
    ite_eq_right (not_le.mpr hp),
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta (n := n) (m := k + 1) p]
  congr 1 <;> push_cast <;> ring

/-- Exact binomial tail expression for `(knCBox k n).upper` on `[0, 1)`. -/
theorem knCBox_upper_eq_binomial {k n : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) :
    (knCBox k n).upper p = Bin(n, p).real {j : ℕ | k ≤ j} := by
  rw [knCBox_upper_def, ite_eq_right (not_lt.mpr (unitInterval.nonneg p)),
    ite_eq_right (not_le.mpr hp),
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta (n := n) (m := k) p]

/-- When `k < n`, `(knCBox k n).lower` equals `regularizedIncompleteBeta (k + 1) (n - k)`
everywhere on `ℝ` and is continuous. -/
theorem knCBox_lower_eq_beta {k n : ℕ} (hkn : k < n) (p : ℝ) :
    (knCBox k n).lower p =
      TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) p := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  rw [knCBox_lower_def]
  split_ifs with h0 h1
  · exact (TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ h0).symm
  · exact (TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb h1).symm
  · rfl

/-- When `0 < k`, `(knCBox k n).upper` equals `regularizedIncompleteBeta k (n - k + 1)`
everywhere on `ℝ` and is continuous. -/
theorem knCBox_upper_eq_beta {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (p : ℝ) :
    (knCBox k n).upper p =
      TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) p := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hb : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  rw [knCBox_upper_def]
  split_ifs with h0 h1
  · exact (TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ h0).symm
  · exact (TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb h1).symm
  · rfl

/-- For `k < n`, `(knCBox k n).lower` is continuous everywhere on `ℝ`. -/
theorem continuous_knCBox_lower {k n : ℕ} (hkn : k < n) : Continuous (knCBox k n).lower := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [show (knCBox k n).lower = fun p ↦
      TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) p from
    funext (knCBox_lower_eq_beta hkn)]
  exact TauCeti.continuous_regularizedIncompleteBeta ha.ne' ((n : ℝ) - k)

/-- For `0 < k ≤ n`, `(knCBox k n).upper` is continuous everywhere on `ℝ`. -/
theorem continuous_knCBox_upper {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    Continuous (knCBox k n).upper := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  rw [show (knCBox k n).upper = fun p ↦
      TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) p from
    funext (knCBox_upper_eq_beta hk0 hkn)]
  exact TauCeti.continuous_regularizedIncompleteBeta ha.ne' ((n : ℝ) - k + 1)

/-- Every binomial confidence box `knCBox k n` (`k ≤ n`) is a valid unit-interval probability
box (`IsUnitProbBox`). -/
theorem isUnitProbBox_knCBox {k n : ℕ} (hkn : k ≤ n) : IsUnitProbBox (knCBox k n) := by
  have hlo_cdf : IsUnitCdf (knCBox k n).lower := by
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · have hfn : (knCBox k k).lower = fun p ↦ if 1 ≤ p then (1 : ℝ) else 0 := by
        ext p
        rw [knCBox_lower_def]
        rcases lt_or_ge p 0 with h0 | h0
        · rw [ite_eq_left h0, ite_eq_right (by linarith)]
        · rcases le_or_gt 1 p with h1 | h1
          · rw [ite_eq_right (not_lt.mpr h0), ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right (not_lt.mpr h0), ite_eq_right (not_le.mpr h1),
              ite_eq_right (not_le.mpr h1), sub_self,
              TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl]
      rw [isUnitCdf_iff, hfn]
      refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ ite_eq_right (by linarith),
        fun x hx ↦ ite_eq_left hx⟩
      · dsimp only; split_ifs <;> linarith
      · rcases lt_or_ge x 1 with hx | hx
        · exact ((continuousAt_const (y := (0 : ℝ))).congr
            (Filter.eventually_of_mem (Iio_mem_nhds hx)
              fun y hy ↦ by simp [not_le.mpr (mem_Iio.mp hy)])).continuousWithinAt
        · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
            (fun y hy ↦ by simp [hx.trans hy]) (by simp [hx])
    · have hfn : (knCBox k n).lower = fun p ↦
          TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) p :=
        funext (knCBox_lower_eq_beta hlt)
      have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hb : (0 : ℝ) < (n : ℝ) - k := by
        have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt; linarith
      rw [isUnitCdf_iff, hfn]
      exact ⟨TauCeti.regularizedIncompleteBeta_monotone _ _,
        fun x ↦
          (TauCeti.continuous_regularizedIncompleteBeta ha.ne'
            ((n : ℝ) - k)).continuousAt.continuousWithinAt,
        fun x hx ↦ TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ hx,
        fun x hx ↦ TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb hx⟩
  have hhi_cdf : IsUnitCdf (knCBox k n).upper := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hfn : (knCBox 0 n).upper = fun p ↦ if p < 0 then (0 : ℝ) else 1 := by
        ext p
        rw [knCBox_upper_def]
        rcases lt_or_ge p 0 with h0 | h0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rcases le_or_gt 1 p with h1 | h1
          · rw [ite_eq_right (not_lt.mpr h0), ite_eq_left h1, ite_eq_right (not_lt.mpr h0)]
          · rw [ite_eq_right (not_lt.mpr h0), ite_eq_right (not_le.mpr h1),
              ite_eq_right (not_lt.mpr h0), Nat.cast_zero, sub_zero]
            exact TauCeti.regularizedIncompleteBeta_zero_left (by positivity) h0
      rw [isUnitCdf_iff, hfn]
      refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ ite_eq_left hx,
        fun x hx ↦ ite_eq_right (by linarith)⟩
      · dsimp only; split_ifs <;> linarith
      · rcases lt_or_ge x 0 with hx | hx
        · exact ((continuousAt_const (y := (0 : ℝ))).congr
            (Filter.eventually_of_mem (Iio_mem_nhds hx)
              fun y hy ↦ by simp [mem_Iio.mp hy])).continuousWithinAt
        · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
            (fun y hy ↦ by simp [not_lt.mpr (hx.trans hy)]) (by simp [not_lt.mpr hx])
    · have hfn : (knCBox k n).upper = fun p ↦
          TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) p :=
        funext (knCBox_upper_eq_beta hk0 hkn)
      have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
      have hb : (0 : ℝ) < (n : ℝ) - k + 1 := by
        have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn; linarith
      rw [isUnitCdf_iff, hfn]
      exact ⟨TauCeti.regularizedIncompleteBeta_monotone _ _,
        fun x ↦
          (TauCeti.continuous_regularizedIncompleteBeta ha.ne'
            ((n : ℝ) - k + 1)).continuousAt.continuousWithinAt,
        fun x hx ↦ TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ hx,
        fun x hx ↦ TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb hx⟩
  refine ⟨?_, hlo_cdf, hhi_cdf⟩
  rw [isProbBox_iff]
  refine ⟨hlo_cdf.monotone, hhi_cdf.monotone, fun x ↦ (hlo_cdf.mem_Icc x).1, fun x ↦ ?_,
    fun x ↦ (hhi_cdf.mem_Icc x).2⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [hlo_cdf.eq_zero_of_lt_zero hx0, hhi_cdf.eq_zero_of_lt_zero hx0]
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [hlo_cdf.eq_one_of_one_le hx1, hhi_cdf.eq_one_of_one_le hx1]
    · rcases eq_or_lt_of_le hkn with rfl | hlt
      · rw [knCBox_lower_def, ite_eq_right (not_lt.mpr hx0), ite_eq_right (not_le.mpr hx1),
          sub_self, TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl]
        exact (hhi_cdf.mem_Icc x).1
      · let p : unitInterval := ⟨x, hx0, hx1.le⟩
        rw [show (knCBox k n).lower x = (knCBox k n).lower p from rfl,
          show (knCBox k n).upper x = (knCBox k n).upper p from rfl,
          knCBox_lower_eq_binomial hx1, knCBox_upper_eq_binomial hx1]
        exact measureReal_mono fun j hj ↦ Nat.le_of_succ_le hj

/-- **Clopper–Pearson duality for `knCBox`** (`samplepaper.tex:279`, Ferson et al. 2014):
the upper and lower CDFs of `knCBox k n` invert `Statistics.clopperPearsonUpper` and
`Statistics.clopperPearsonLower`. -/
theorem clopperPearson_knCBox_duality {k n : ℕ} (hk0 : 0 < k) (hkn : k < n) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (p : unitInterval) (hp : (p : ℝ) < 1) :
    ((knCBox k n).lower (Statistics.clopperPearsonUpper k n α) = 1 - α) ∧
    ((knCBox k n).upper (Statistics.clopperPearsonLower k n α) = α) ∧
    (Statistics.clopperPearsonUpper k n α ≤ (p : ℝ) ↔ 1 - α ≤ (knCBox k n).lower p) ∧
    (Statistics.clopperPearsonLower k n α ≤ (p : ℝ) ↔ α ≤ (knCBox k n).upper p) := by
  have : IsProbabilityMeasure (Bin(n, p)) := inferInstance
  have hsub : ({j : ℕ | k + 1 ≤ j} : Set ℕ) = (Set.Iic k)ᶜ := by
    ext j; simp
  have hup_mem := Statistics.clopperPearsonUpper_mem_Ioo hkn hα
  have hlo_mem := Statistics.clopperPearsonLower_mem_Ioo hk0 hkn.le hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · let q : unitInterval := ⟨Statistics.clopperPearsonUpper k n α, hup_mem.1.le, hup_mem.2.le⟩
    rw [show (knCBox k n).lower (Statistics.clopperPearsonUpper k n α) =
        (knCBox k n).lower q from rfl, knCBox_lower_eq_binomial hup_mem.2, hsub,
      probReal_compl_eq_one_sub measurableSet_Iic,
      Statistics.binomial_real_Iic_clopperPearsonUpper hkn hα]
  · let q : unitInterval := ⟨Statistics.clopperPearsonLower k n α, hlo_mem.1.le, hlo_mem.2.le⟩
    rw [show (knCBox k n).upper (Statistics.clopperPearsonLower k n α) =
        (knCBox k n).upper q from rfl, knCBox_upper_eq_binomial hlo_mem.2]
    simpa [Set.Ici_def] using Statistics.binomial_real_Ici_clopperPearsonLower hk0 hkn.le hα
  · rw [Statistics.clopperPearsonUpper_le_iff hkn p hα, knCBox_lower_eq_binomial hp, hsub,
      probReal_compl_eq_one_sub measurableSet_Iic]
    constructor <;> intro h <;> linarith
  · rw [Statistics.clopperPearsonLower_le_iff hk0 hkn.le p hα, knCBox_upper_eq_binomial hp]
    rfl

/-! ### 3. Copula-Coupled Convolution for `corrAnd` and Erratum 2 (Eqs. 7–8) -/

/-- Standard CDF `P(C_ρ(X, Y) ≤ z)` for random variables `(X, Y)` with marginals `μ, ν` and
upper-level copula `C` (Section 4). -/
def corrAndCdf (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) : ℝ :=
  (copulaCoupling C μ ν).real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 ≤ z}

/-- Strict sublevel integral `∫_{C_ρ < z} dC(F_X, F_Y)` matching `f{z}` at `samplepaper.tex:327`. -/
def corrAndStrictCdf (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) : ℝ :=
  (copulaCoupling C μ ν).real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 < z}

theorem corrAndCdf_def (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) :
    corrAndCdf μ ν C ρ z =
      (copulaCoupling C μ ν).real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 ≤ z} := by rfl

theorem corrAndStrictCdf_def (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) :
    corrAndStrictCdf μ ν C ρ z =
      (copulaCoupling C μ ν).real {p : ℝ × ℝ | corrAnd ρ p.1 p.2 < z} := by rfl

private lemma measurable_corrAnd_eval (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2) :=
  (continuous_corrAnd ρ).measurable

/-- `corrAndCdf` equals the pushforward CDF of `corrAnd ρ` under `copulaCoupling C μ ν`. -/
theorem corrAndCdf_eq_cdf_map (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) :
    corrAndCdf μ ν C ρ z =
      cdf ((copulaCoupling C μ ν).map (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2)) z := by
  rw [corrAndCdf_def,
    Measure.cdf_map _ _ (measurable_corrAnd_eval ρ).aemeasurable]
  rfl

private lemma copula_measure_ae_mem_Ioo (C : Copula) :
    ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hae1 : ∀ᵐ p : ℝ × ℝ ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.fst, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Ioo_unitUniformMeasure
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.snd, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]; exact ae_mem_Ioo_unitUniformMeasure
  exact hae1.and hae2

private lemma corrAndCdf_eq_copula_measure (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) :
    corrAndCdf μ ν C ρ z =
      C.measure.real {p : ℝ × ℝ | corrAnd ρ (μ.quantile p.1) (ν.quantile p.2) ≤ z} := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk (ν.measurable_quantile.comp measurable_snd)
  have hs : MeasurableSet {p : ℝ × ℝ | corrAnd ρ p.1 p.2 ≤ z} :=
    measurableSet_le (measurable_corrAnd_eval ρ) measurable_const
  rw [corrAndCdf_def, copulaCoupling_def, map_measureReal_apply hm hs]
  rfl

private lemma corrAndStrictCdf_eq_copula_measure (μ ν : Measure ℝ) (C : Copula) (ρ z : ℝ) :
    corrAndStrictCdf μ ν C ρ z =
      C.measure.real {p : ℝ × ℝ | corrAnd ρ (μ.quantile p.1) (ν.quantile p.2) < z} := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) :=
    (μ.measurable_quantile.comp measurable_fst).prodMk (ν.measurable_quantile.comp measurable_snd)
  have hs : MeasurableSet {p : ℝ × ℝ | corrAnd ρ p.1 p.2 < z} :=
    measurableSet_lt (measurable_corrAnd_eval ρ) measurable_const
  rw [corrAndStrictCdf_def, copulaCoupling_def, map_measureReal_apply hm hs]
  rfl

private lemma measureReal_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-- Antitonicity of `corrAndCdf` and `corrAndStrictCdf` under FSD-ordered marginals and `ρ`:
increasing `(cdf μ, cdf ν)` (stochastically smaller `(X, Y)`) or decreasing `ρ` increases the
output CDF `P(C_ρ(X, Y) ≤ z)`. -/
theorem corrAndCdf_anti {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ₁ : ∀ᵐ x ∂μ₁, x ∈ Set.Icc (0 : ℝ) 1) (hμ₂ : ∀ᵐ x ∂μ₂, x ∈ Set.Icc (0 : ℝ) 1)
    (hν₁ : ∀ᵐ y ∂ν₁, y ∈ Set.Icc (0 : ℝ) 1) (hν₂ : ∀ᵐ y ∂ν₂, y ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ x, cdf μ₁ x ≤ cdf μ₂ x) (hν : ∀ y, cdf ν₁ y ≤ cdf ν₂ y)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (C : Copula) (z : ℝ) :
    corrAndCdf μ₁ ν₁ C ρ₂ z ≤ corrAndCdf μ₂ ν₂ C ρ₁ z ∧
    corrAndStrictCdf μ₁ ν₁ C ρ₂ z ≤ corrAndStrictCdf μ₂ ν₂ C ρ₁ z := by
  have hqμ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ₂.quantile t ≤ μ₁.quantile t :=
    fun t ht ↦ Measure.cdf_le_iff_quantile_le μ₂ μ₁ |>.mp hμ t ht.1 ht.2
  have hqν : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ν₂.quantile t ≤ ν₁.quantile t :=
    fun t ht ↦ Measure.cdf_le_iff_quantile_le ν₂ ν₁ |>.mp hν t ht.1 ht.2
  have hae : ∀ᵐ p ∂C.measure,
      corrAnd ρ₁ (μ₂.quantile p.1) (ν₂.quantile p.2) ≤
        corrAnd ρ₂ (μ₁.quantile p.1) (ν₁.quantile p.2) := by
    filter_upwards [copula_measure_ae_mem_Ioo C] with p hp
    have hx₁ : μ₁.quantile p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ordConnected_Icc.quantile_mem hμ₁ hp.1.1 hp.1.2
    have hx₂ : μ₂.quantile p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ordConnected_Icc.quantile_mem hμ₂ hp.1.1 hp.1.2
    have hy₁ : ν₁.quantile p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ordConnected_Icc.quantile_mem hν₁ hp.2.1 hp.2.2
    have hy₂ : ν₂.quantile p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ordConnected_Icc.quantile_mem hν₂ hp.2.1 hp.2.2
    exact corrAnd_mono_all hρ hx₂ hx₁ (hqμ p.1 hp.1) hy₂ hy₁ (hqν p.2 hp.2)
  refine ⟨?_, ?_⟩
  · rw [corrAndCdf_eq_copula_measure, corrAndCdf_eq_copula_measure]
    refine measureReal_mono_ae ?_
    filter_upwards [hae] with p hp hle
    exact hp.trans hle
  · rw [corrAndStrictCdf_eq_copula_measure, corrAndStrictCdf_eq_copula_measure]
    refine measureReal_mono_ae ?_
    filter_upwards [hae] with p hp hlt
    exact hp.trans_lt hlt

/-- **Repaired** copula-coupled `corrAnd` p-box convolution (Section 4, Eqs. 7–8 repaired):
`lower` uses `ρHi` with `(X.lower, Y.lower)` and `upper` uses `ρLo` with `(X.upper, Y.upper)`. -/
def corrAndPBox (X Y : ProbBox) (C : Copula) (ρLo ρHi : ℝ) : ProbBox where
  lower z := corrAndCdf (measureOfUnitCdf X.lower) (measureOfUnitCdf Y.lower) C ρHi z
  upper z := corrAndCdf (measureOfUnitCdf X.upper) (measureOfUnitCdf Y.upper) C ρLo z

/-- Strict sublevel variant (`< z`) of `corrAndPBox` corresponding to `f{z}` at
`samplepaper.tex:327`. -/
def corrAndStrictPBox (X Y : ProbBox) (C : Copula) (ρLo ρHi : ℝ) : ProbBox where
  lower z := corrAndStrictCdf (measureOfUnitCdf X.lower) (measureOfUnitCdf Y.lower) C ρHi z
  upper z := corrAndStrictCdf (measureOfUnitCdf X.upper) (measureOfUnitCdf Y.upper) C ρLo z

/-- **Paper's literal Eqs. (7)–(8)** (`samplepaper.tex:331-334`), which erroneously place
`ρLo` in `lower` and `ρHi` in `upper`. -/
def paperPBoxAnd (X Y : ProbBox) (C : Copula) (ρLo ρHi : ℝ) : ProbBox where
  lower z := corrAndStrictCdf (measureOfUnitCdf X.lower) (measureOfUnitCdf Y.lower) C ρLo z
  upper z := corrAndStrictCdf (measureOfUnitCdf X.upper) (measureOfUnitCdf Y.upper) C ρHi z

theorem corrAndPBox_def (X Y : ProbBox) (C : Copula) (ρLo ρHi : ℝ) :
    corrAndPBox X Y C ρLo ρHi =
      ⟨fun z ↦ corrAndCdf (measureOfUnitCdf X.lower) (measureOfUnitCdf Y.lower) C ρHi z,
       fun z ↦ corrAndCdf (measureOfUnitCdf X.upper) (measureOfUnitCdf Y.upper) C ρLo z⟩ := by
  rfl

theorem corrAndStrictPBox_def (X Y : ProbBox) (C : Copula) (ρLo ρHi : ℝ) :
    corrAndStrictPBox X Y C ρLo ρHi =
      ⟨fun z ↦ corrAndStrictCdf (measureOfUnitCdf X.lower) (measureOfUnitCdf Y.lower) C ρHi z,
       fun z ↦ corrAndStrictCdf (measureOfUnitCdf X.upper) (measureOfUnitCdf Y.upper) C ρLo z⟩ := by
  rfl

theorem paperPBoxAnd_def (X Y : ProbBox) (C : Copula) (ρLo ρHi : ℝ) :
    paperPBoxAnd X Y C ρLo ρHi =
      ⟨fun z ↦ corrAndStrictCdf (measureOfUnitCdf X.lower) (measureOfUnitCdf Y.lower) C ρLo z,
       fun z ↦ corrAndStrictCdf (measureOfUnitCdf X.upper) (measureOfUnitCdf Y.upper) C ρHi z⟩ := by
  rfl

/-- Unit-interval CDF of the point-mass distribution `δ_{1/2}`. -/
def diracHalfCdf (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

/-- Definitional unfolding of `diracHalfCdf`. -/
theorem diracHalfCdf_def (x : ℝ) : diracHalfCdf x = if x < 1 / 2 then 0 else 1 := by rfl

/-- The Dirac point-mass CDF `diracHalfCdf` at `1 / 2` satisfies `IsUnitCdf`. -/
theorem isUnitCdf_diracHalfCdf : IsUnitCdf diracHalfCdf := by
  have hfn : diracHalfCdf = fun x ↦ if x < 1 / 2 then (0 : ℝ) else 1 := funext diracHalfCdf_def
  rw [isUnitCdf_iff, hfn]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ ite_eq_left (by linarith),
    fun x hx ↦ ite_eq_right (by linarith)⟩
  · dsimp only; split_ifs <;> linarith
  · rcases lt_or_ge x (1 / 2) with hx | hx
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx)
          fun y hy ↦ (ite_eq_left (mem_Iio.mp hy)).symm)).continuousWithinAt
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun y hy ↦ ite_eq_right (not_lt.mpr (hx.trans hy))) (ite_eq_right (not_lt.mpr hx))

private lemma unitQuantile_diracHalfCdf {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    unitQuantile diracHalfCdf t = 1 / 2 := by
  apply le_antisymm
  · rw [unitQuantile_le_iff isUnitCdf_diracHalfCdf ht1 (by constructor <;> norm_num),
      diracHalfCdf_def, ite_eq_right (by norm_num)]
    exact ht1
  · rw [unitQuantile_def]
    refine le_csInf ⟨1 / 2, ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩ fun y hy ↦ ?_
    · rw [diracHalfCdf_def, ite_eq_right (by norm_num)]; exact ht1
    · by_contra hlt
      have h0 : diracHalfCdf y = 0 := by rw [diracHalfCdf_def, ite_eq_left (not_le.mp hlt)]
      linarith [hy.2]

/-- **Erratum 2 Disproof** (`samplepaper.tex:331-334`, Eqs. 7–8):
for point-mass inputs `X = Y = δ_{1/2}`, `C_XY = Π`, `ρ = [1/2, 1]`, and `z = 2/5`, the paper's
displayed formulas invert `ρLo` and `ρHi`, yielding `lower(2/5) = 1 > 0 = upper(2/5)` and thus
failing `IsProbBox` (both for `< z` and `≤ z`). -/
theorem erratum2_paperPBox_disproof :
    let B : ProbBox := ⟨diracHalfCdf, diracHalfCdf⟩
    IsUnitProbBox B ∧
    ((paperPBoxAnd B B Copula.indep (1 / 2) 1).lower (2 / 5) = 1 ∧
      (paperPBoxAnd B B Copula.indep (1 / 2) 1).upper (2 / 5) = 0 ∧
      ¬ IsProbBox (paperPBoxAnd B B Copula.indep (1 / 2) 1)) ∧
    (corrAndCdf (measureOfUnitCdf B.lower) (measureOfUnitCdf B.lower) Copula.indep (1 / 2)
        (2 / 5) = 1 ∧
      corrAndCdf (measureOfUnitCdf B.upper) (measureOfUnitCdf B.upper) Copula.indep 1
        (2 / 5) = 0) := by
  intro B
  have hB : IsUnitProbBox B := ⟨⟨isUnitCdf_diracHalfCdf.monotone, isUnitCdf_diracHalfCdf.monotone,
    fun x ↦ (isUnitCdf_diracHalfCdf.mem_Icc x).1, fun _ ↦ le_rfl,
    fun x ↦ (isUnitCdf_diracHalfCdf.mem_Icc x).2⟩, isUnitCdf_diracHalfCdf, isUnitCdf_diracHalfCdf⟩
  have hmeas : measureOfUnitCdf diracHalfCdf = Measure.dirac (1 / 2) := by
    rw [measureOfUnitCdf_def]
    have hae : unitQuantile diracHalfCdf =ᵐ[unitUniformMeasure] fun _ ↦ (1 / 2 : ℝ) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with t ht
      exact unitQuantile_diracHalfCdf ht.1 ht.2.le
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hcoup : copulaCoupling Copula.indep (Measure.dirac (1 / 2)) (Measure.dirac (1 / 2)) =
      Measure.dirac ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    rw [copulaCoupling_indep, Measure.dirac_prod_dirac]
  have hval_half : corrAnd (1 / 2) (1 / 2) (1 / 2) = 3 / 8 := by
    have hp : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2) * (1 - 1 / 2) = (1 / 4) ^ 2 := by norm_num
    rw [corrAnd_def, frechetW_def, frechetM_def, lucasModel_def, hp, Real.sqrt_sq (by norm_num)]
    norm_num
  have hval_one : corrAnd 1 (1 / 2) (1 / 2) = 1 / 2 := by
    rw [corrAnd_one (by constructor <;> norm_num) (by constructor <;> norm_num), frechetM_def]
    norm_num
  have hc1 : ∀ ρ, corrAndStrictCdf (Measure.dirac (1 / 2)) (Measure.dirac (1 / 2))
      Copula.indep ρ (2 / 5) = if corrAnd ρ (1 / 2) (1 / 2) < 2 / 5 then 1 else 0 := by
    intro ρ
    rw [corrAndStrictCdf_def, hcoup, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_lt (measurable_corrAnd_eval ρ) measurable_const),
      Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h : corrAnd ρ (1 / 2) (1 / 2) < 2 / 5
    · rw [ite_eq_left h, ite_eq_left h, ENNReal.toReal_one]
    · rw [ite_eq_right h, ite_eq_right h, ENNReal.toReal_zero]
  have hc2 : ∀ ρ, corrAndCdf (Measure.dirac (1 / 2)) (Measure.dirac (1 / 2))
      Copula.indep ρ (2 / 5) = if corrAnd ρ (1 / 2) (1 / 2) ≤ 2 / 5 then 1 else 0 := by
    intro ρ
    rw [corrAndCdf_def, hcoup, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_le (measurable_corrAnd_eval ρ) measurable_const),
      Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h : corrAnd ρ (1 / 2) (1 / 2) ≤ 2 / 5
    · rw [ite_eq_left h, ite_eq_left h, ENNReal.toReal_one]
    · rw [ite_eq_right h, ite_eq_right h, ENNReal.toReal_zero]
  have hlo : (paperPBoxAnd B B Copula.indep (1 / 2) 1).lower (2 / 5) = 1 := by
    change corrAndStrictCdf (measureOfUnitCdf diracHalfCdf) (measureOfUnitCdf diracHalfCdf)
      Copula.indep (1 / 2) (2 / 5) = 1
    rw [hmeas, hc1, hval_half, ite_eq_left (by norm_num)]
  have hhi : (paperPBoxAnd B B Copula.indep (1 / 2) 1).upper (2 / 5) = 0 := by
    change corrAndStrictCdf (measureOfUnitCdf diracHalfCdf) (measureOfUnitCdf diracHalfCdf)
      Copula.indep 1 (2 / 5) = 0
    rw [hmeas, hc1, hval_one, ite_eq_right (by norm_num)]
  refine ⟨hB, ⟨hlo, hhi, fun hprob ↦ by linarith [hprob.lower_le_upper (2 / 5)]⟩, ?_, ?_⟩
  · change corrAndCdf (measureOfUnitCdf diracHalfCdf) (measureOfUnitCdf diracHalfCdf)
      Copula.indep (1 / 2) (2 / 5) = 1
    rw [hmeas, hc2, hval_half, ite_eq_left (by norm_num)]
  · change corrAndCdf (measureOfUnitCdf diracHalfCdf) (measureOfUnitCdf diracHalfCdf)
      Copula.indep 1 (2 / 5) = 0
    rw [hmeas, hc2, hval_one, ite_eq_right (by norm_num)]

private lemma isUnitCdf_corrAndCdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) (C : Copula) (ρ : ℝ) :
    IsUnitCdf (corrAndCdf μ ν C ρ) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2) := measurable_corrAnd_eval ρ
  have : IsProbabilityMeasure (copulaCoupling C μ ν) := inferInstance
  have : IsProbabilityMeasure ((copulaCoupling C μ ν).map (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hf : corrAndCdf μ ν C ρ =
      cdf ((copulaCoupling C μ ν).map (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2)) :=
    funext (corrAndCdf_eq_cdf_map μ ν C ρ)
  have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(copulaCoupling C μ ν),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(copulaCoupling C μ ν), p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mp ?_
      change ∀ᵐ x ∂(copulaCoupling C μ ν).fst, x ∈ Set.Icc (0 : ℝ) 1
      rw [(isCoupling_copulaCoupling C μ ν).fst_eq]; exact hμ
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(copulaCoupling C μ ν), p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mp ?_
      change ∀ᵐ x ∂(copulaCoupling C μ ν).snd, x ∈ Set.Icc (0 : ℝ) 1
      rw [(isCoupling_copulaCoupling C μ ν).snd_eq]; exact hν
    exact hae1.and hae2
  have hae_img : ∀ᵐ z ∂((copulaCoupling C μ ν).map (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2)),
      z ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hae_mem] with p hp
    exact corrAnd_mem_Icc ρ hp.1 hp.2
  rw [isUnitCdf_iff, hf]
  refine ⟨monotone_cdf _, fun x ↦ (cdf _).right_continuous x,
    fun x hx ↦ Measure.cdf_eq_zero_of_ae_lt _ ?_,
    fun x hx ↦ Measure.cdf_eq_one_of_ae_le _ ?_⟩
  · filter_upwards [hae_img] with z hz; exact hx.trans_le hz.1
  · filter_upwards [hae_img] with z hz; exact hz.2.trans hx

/-- **Sharp Repaired Copula-Coupled Convolution Theorem (Eqs. 7–8 repaired)**:
for any unit-interval p-boxes `X, Y`, upper-level copula `C`, and `ρLo ≤ ρHi`,
`corrAndPBox X Y C ρLo ρHi` is a valid `IsUnitProbBox` that encloses `corrAndCdf μ ν C ρ`
(and `corrAndStrictPBox` encloses `corrAndStrictCdf μ ν C ρ`) for every enclosed marginal pair
`(μ, ν)` and correlation `ρ ∈ [ρLo, ρHi]`, with both bounds attained. -/
theorem corrAndPBox_repaired {X Y : ProbBox} (hX : IsUnitProbBox X) (hY : IsUnitProbBox Y)
    (C : Copula) {ρLo ρHi : ℝ} (hρ : ρLo ≤ ρHi) :
    let Z := corrAndPBox X Y C ρLo ρHi
    let μLo := measureOfUnitCdf X.lower
    let νLo := measureOfUnitCdf Y.lower
    let μHi := measureOfUnitCdf X.upper
    let νHi := measureOfUnitCdf Y.upper
    IsUnitProbBox Z ∧
    (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ x, X.lower x ≤ cdf μ x ∧ cdf μ x ≤ X.upper x) →
      (∀ y, Y.lower y ≤ cdf ν y ∧ cdf ν y ≤ Y.upper y) →
      ∀ ⦃ρ : ℝ⦄, ρ ∈ Set.Icc ρLo ρHi → ∀ z : ℝ,
        (Z.lower z ≤ corrAndCdf μ ν C ρ z ∧ corrAndCdf μ ν C ρ z ≤ Z.upper z) ∧
        ((corrAndStrictPBox X Y C ρLo ρHi).lower z ≤ corrAndStrictCdf μ ν C ρ z ∧
          corrAndStrictCdf μ ν C ρ z ≤ (corrAndStrictPBox X Y C ρLo ρHi).upper z)) ∧
    (∀ z : ℝ,
      Z.lower z = corrAndCdf μLo νLo C ρHi z ∧ Z.upper z = corrAndCdf μHi νHi C ρLo z) := by
  intro Z μLo νLo μHi νHi
  have : IsProbabilityMeasure μLo := isProbabilityMeasure_measureOfUnitCdf hX.2.1
  have : IsProbabilityMeasure νLo := isProbabilityMeasure_measureOfUnitCdf hY.2.1
  have : IsProbabilityMeasure μHi := isProbabilityMeasure_measureOfUnitCdf hX.2.2
  have : IsProbabilityMeasure νHi := isProbabilityMeasure_measureOfUnitCdf hY.2.2
  have hμLo := ae_mem_Icc_measureOfUnitCdf hX.2.1
  have hνLo := ae_mem_Icc_measureOfUnitCdf hY.2.1
  have hμHi := ae_mem_Icc_measureOfUnitCdf hX.2.2
  have hνHi := ae_mem_Icc_measureOfUnitCdf hY.2.2
  have hlo_cdf : IsUnitCdf Z.lower := isUnitCdf_corrAndCdf hμLo hνLo C ρHi
  have hhi_cdf : IsUnitCdf Z.upper := isUnitCdf_corrAndCdf hμHi hνHi C ρLo
  have hle : ∀ z, Z.lower z ≤ Z.upper z := fun z ↦
    (corrAndCdf_anti hμLo hμHi hνLo hνHi
      (fun x ↦ by rw [cdf_measureOfUnitCdf hX.2.1, cdf_measureOfUnitCdf hX.2.2]
                  exact hX.1.lower_le_upper x)
      (fun y ↦ by rw [cdf_measureOfUnitCdf hY.2.1, cdf_measureOfUnitCdf hY.2.2]
                  exact hY.1.lower_le_upper y)
      hρ C z).1
  refine ⟨⟨⟨hlo_cdf.monotone, hhi_cdf.monotone, fun z ↦ (hlo_cdf.mem_Icc z).1, hle,
      fun z ↦ (hhi_cdf.mem_Icc z).2⟩, hlo_cdf, hhi_cdf⟩, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
  intro μ ν _ _ hμenc hνenc ρ hρm z
  have hμ := ae_mem_Icc_of_probBox hX hμenc
  have hν := ae_mem_Icc_of_probBox hY hνenc
  have h1 := corrAndCdf_anti hμLo hμ hνLo hν
    (fun x ↦ by rw [cdf_measureOfUnitCdf hX.2.1]; exact (hμenc x).1)
    (fun y ↦ by rw [cdf_measureOfUnitCdf hY.2.1]; exact (hνenc y).1)
    hρm.2 C z
  have h2 := corrAndCdf_anti hμ hμHi hν hνHi
    (fun x ↦ by rw [cdf_measureOfUnitCdf hX.2.2]; exact (hμenc x).2)
    (fun y ↦ by rw [cdf_measureOfUnitCdf hY.2.2]; exact (hνenc y).2)
    hρm.1 C z
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

end Papers.arxiv_2207_10583

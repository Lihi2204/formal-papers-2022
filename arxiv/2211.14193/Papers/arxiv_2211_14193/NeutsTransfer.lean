module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v1, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.NeutsEmbeddedTransfer

/-!
# Neuts Catastrophe Chain: Transfer, Coupling, and Phase Classification

Transfers recurrence, transience, positive recurrence, and null recurrence between Neuts' chain
`(Y_n)` (`neutsKernel ⟨1 - p, ...⟩ (νβ.prod μZ)`) and the embedded chain `(X'_n)`
(`catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ))`),
derives Theorems 1, 2, and 3 (`main.tex:83-109`, `144-151`, `584-615`) for `(Y_n)` in `(p, μZ)`
and `pCat` forms, packages Section 5 coupling, and proves the phase separation theorem
(`main.tex:612-615`) of Fontes, Machado, and Schinazi (`arXiv:2211.14193v1`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval

/-! ### Part 1: Positive & null recurrence transfer at `0` and all-state extensions -/

private lemma catastropheKernel_compoundGeom_singleton_zero_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) (μZ : Measure ℕ)
    (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) < 1}) (y : ℕ) :
    0 < (catastropheKernel (νβ.prod (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ)) y) {0} := by
  rw [catastropheKernel_apply,
    lintegral_pos_iff_support (measurable_catastropheStepMeasure_singleton y 0)]
  refine lt_of_lt_of_le ?_ (measure_mono (show {b : unitInterval | (b : ℝ) < 1} ×ˢ {0} ⊆
      Function.support (fun q ↦ catastropheStepMeasure y q {0}) from fun q hq ↦ by
    rw [Function.mem_support, catastropheStepMeasure_singleton, show q.2 = 0 from hq.2]
    simp only [Nat.zero_le, ↓reduceIte, tsub_zero, binomial_singleton, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, one_mul]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (sub_pos.mpr hq.1) y)).ne'))
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hνβ.ne' (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2))
    (compoundRandomSum_geometricMeasure_singleton_zero
      (show (⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ : unitInterval) ≠ 0 from
        ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne') μZ)).ne'

private lemma isPosRec_zero_of_invariant_prob {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hκ0 : ∀ y : ℕ, 0 < κ y {0}) :
    κ.IsPositiveRecurrent 0 := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℕ, 0 < π {y₀} := by
    by_contra h; push Not at h
    have h0 : π (⋃ y : ℕ, {y}) = 0 := measure_iUnion_null fun y ↦ le_antisymm (h y) bot_le
    rw [Set.iUnion_of_singleton, measure_univ] at h0; exact one_ne_zero h0
  have hπ0 : 0 < π {0} := calc
    0 < κ y₀ {0} * π {y₀} := ENNReal.mul_pos (hκ0 y₀).ne' hy₀.ne'
    _ = ∫⁻ y, ({y₀} : Set ℕ).indicator (fun _ ↦ κ y₀ {0}) y ∂π := by
        rw [lintegral_indicator (measurableSet_singleton y₀), setLIntegral_const]
    _ ≤ ∫⁻ y, κ y {0} ∂π := lintegral_mono fun y ↦ by by_cases hy : y = y₀ <;> simp [hy]
    _ = π {0} := by rw [← Measure.bind_apply (measurableSet_singleton 0) κ.aemeasurable, hπ.def]
  have hmul : π {0} * κ.meanReturnTime 0 ≤ 1 := by
    simpa only [measure_univ] using hπ.apply_singleton_mul_meanReturnTime_le 0
  rw [Kernel.isPositiveRecurrent_iff]; by_contra htop
  rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top hπ0.ne'] at hmul
  exact not_le_of_gt ENNReal.one_lt_top hmul

/-- Positive recurrence equivalence at state `0` between Neuts' chain `(Y_n)` and the embedded
catastrophe chain `(X'_n)` (`main.tex:614-615`). -/
theorem isPositiveRecurrent_neutsKernel_iff_catastropheKernel {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) < 1}) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsPositiveRecurrent 0 ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsPositiveRecurrent 0 := by
  have hν_lt : 0 < (νβ.prod μZ) {q : unitInterval × ℕ | (q.1 : ℝ) < 1} := by
    rw [show {q : unitInterval × ℕ | (q.1 : ℝ) < 1} = {b : unitInterval | (b : ℝ) < 1} ×ˢ Set.univ
      by ext; simp, Measure.prod_prod, measure_univ, mul_one]; exact hνβ
  constructor <;> intro hx₀
  · have := hx₀.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
    exact isPosRec_zero_of_invariant_prob ((invariant_neutsKernel_iff_catastropheKernel hp νβ μZ
      _).mpr hx₀.invariant_inv_meanReturnTime_smul_cycleOccupation)
      (catastropheKernel_compoundGeom_singleton_zero_pos hp νβ μZ hνβ)
  · have := hx₀.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
    exact isPosRec_zero_of_invariant_prob ((invariant_neutsKernel_iff_catastropheKernel hp νβ μZ
      _).mp hx₀.invariant_inv_meanReturnTime_smul_cycleOccupation)
      (neutsKernel_singleton_zero_pos (sub_pos.mpr hp.2) hν_lt)

/-- Null recurrence equivalence at state `0` between Neuts' chain `(Y_n)` and the embedded
catastrophe chain `(X'_n)` (`main.tex:614-615`). -/
theorem isNullRecurrent_neutsKernel_iff_catastropheKernel {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) < 1}) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsNullRecurrent 0 ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsNullRecurrent 0 := by
  rw [Kernel.isNullRecurrent_iff_isRecurrent_and_not_isPositiveRecurrent,
    Kernel.isNullRecurrent_iff_isRecurrent_and_not_isPositiveRecurrent,
    isRecurrent_neutsKernel_iff_catastropheKernel hp νβ μZ,
    isPositiveRecurrent_neutsKernel_iff_catastropheKernel hp νβ μZ hνβ]

private lemma communicates_neutsKernel_prod {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (x y : ℕ) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).Communicates x y := by
  obtain ⟨k₀, hk₀, hμZ_k₀⟩ := exists_pos_singleton_of_pos_Ici hμZ
  refine communicates_neutsKernel ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩ hk₀ ?_ ?_ x y
  · rw [show {q : unitInterval × ℕ | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1} =
      {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, measure_univ, mul_one]; exact hνβ
  · rw [show {q : unitInterval × ℕ | q.2 = k₀} = Set.univ ×ˢ ({k₀} : Set ℕ) by ext; simp,
      Measure.prod_prod, measure_univ, one_mul]; exact hμZ_k₀

private lemma communicates_catastropheKernel_prod {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) (μZ : Measure ℕ)
    (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (x y : ℕ) :
    (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
      ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).Communicates x y := by
  obtain ⟨k₀, hk₀, hμZ_k₀⟩ := exists_pos_singleton_of_pos_Ici hμZ
  have hq0 : (⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ : unitInterval) ≠ 0 :=
    ne_of_apply_ne Subtype.val (sub_pos.mpr hp.2).ne'
  have hq1 : (⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ : unitInterval) ≠ 1 :=
    ne_of_apply_ne Subtype.val (sub_lt_self 1 hp.1).ne
  exact communicates_catastropheKernel_compoundRandomSum_geometricMeasure hq0 hq1 hνβ hk₀ hμZ_k₀ x y

/-- All-state recurrence equivalence between `(Y_n)` and `(X'_n)` (`main.tex:614-615`). -/
theorem isRecurrent_neutsKernel_iff_catastropheKernel_state {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (y z : ℕ) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsRecurrent y ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsRecurrent z :=
  (communicates_neutsKernel_prod hp νβ μZ hνβ hμZ y 0).isRecurrent_iff.trans
    ((isRecurrent_neutsKernel_iff_catastropheKernel hp νβ μZ).trans
      (communicates_catastropheKernel_prod hp νβ μZ hνβ hμZ 0 z).isRecurrent_iff)

/-- All-state transience equivalence between `(Y_n)` and `(X'_n)` (`main.tex:614-615`). -/
theorem isTransient_neutsKernel_iff_catastropheKernel_state {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (y z : ℕ) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsTransient y ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsTransient z :=
  (communicates_neutsKernel_prod hp νβ μZ hνβ hμZ y 0).isTransient_iff.trans
    ((isTransient_neutsKernel_iff_catastropheKernel hp νβ μZ).trans
      (communicates_catastropheKernel_prod hp νβ μZ hνβ hμZ 0 z).isTransient_iff)

/-- All-state positive recurrence equivalence between `(Y_n)` and `(X'_n)` (`main.tex:614-615`). -/
theorem isPositiveRecurrent_neutsKernel_iff_catastropheKernel_state {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b | (b : ℝ) ∈ Set.Ioo 0 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (y z : ℕ) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsPositiveRecurrent y ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsPositiveRecurrent z :=
  (communicates_neutsKernel_prod hp νβ μZ hνβ hμZ y 0).isPositiveRecurrent_iff.trans
    ((isPositiveRecurrent_neutsKernel_iff_catastropheKernel hp νβ μZ
        (lt_of_lt_of_le hνβ (measure_mono fun _ hb ↦ hb.2))).trans
      (communicates_catastropheKernel_prod hp νβ μZ hνβ hμZ 0 z).isPositiveRecurrent_iff)

/-- All-state null recurrence equivalence between `(Y_n)` and `(X'_n)` (`main.tex:614-615`). -/
theorem isNullRecurrent_neutsKernel_iff_catastropheKernel_state {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b | (b : ℝ) ∈ Set.Ioo 0 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (y z : ℕ) :
    (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsNullRecurrent y ↔
      (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ))).IsNullRecurrent z :=
  (communicates_neutsKernel_prod hp νβ μZ hνβ hμZ y 0).isNullRecurrent_iff.trans
    ((isNullRecurrent_neutsKernel_iff_catastropheKernel hp νβ μZ
        (lt_of_lt_of_le hνβ (measure_mono fun _ hb ↦ hb.2))).trans
      (communicates_catastropheKernel_prod hp νβ μZ hνβ hμZ 0 z).isNullRecurrent_iff)

/-! ### Part 2: Theorems 1, 2, 3 and Null Recurrence for Neuts' chain `(Y_n)` -/

private lemma pos_Ici_of_zero_eq_zero' {μZ : Measure ℕ} [IsProbabilityMeasure μZ]
    (hμZ0 : μZ {0} = 0) : 0 < μZ {k : ℕ | 1 ≤ k} := by
  rw [show {k : ℕ | 1 ≤ k} = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
    measure_compl (measurableSet_singleton 0) (measure_ne_top μZ _), hμZ0, measure_univ, tsub_zero]
  exact zero_lt_one

/-- **Theorem 1 for Neuts' chain `(Y_n)` (compound-tail form)** (`main.tex:83-90`, `144-151`). -/
theorem thm1_neutsKernel_isRecurrent_of_compoundTail {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ_pos : 0 < μZ {k : ℕ | 1 ≤ k})
    (hlim : limsup (fun t : ℝ ↦ t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) atTop < μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ t * (compoundRandomSumMeasure
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)}) := by isBoundedDefault) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsRecurrent y := fun y ↦
  (isRecurrent_neutsKernel_iff_catastropheKernel_state hp νβ μZ (hνβ_Ioo ▸ zero_lt_one) hμZ_pos
    y y).mpr (thm1_embeddedX_isRecurrent_of_compoundTail hp νβ μZ hνβ_Ioo hμ hμZ_pos hlim hbdd y)

/-- **Theorem 1 for Neuts' chain `(Y_n)` (scaled form)** (`main.tex:83-90`, `144-151`). -/
theorem thm1_neutsKernel_isRecurrent_of_scaled {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0)
    (hlim : limsup (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop <
      ((1 - p) / p) * μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) := by isBoundedDefault) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsRecurrent y := fun y ↦
  (isRecurrent_neutsKernel_iff_catastropheKernel_state hp νβ μZ (hνβ_Ioo ▸ zero_lt_one)
    (pos_Ici_of_zero_eq_zero' hμZ0) y y).mpr
    (thm1_embeddedX_isRecurrent_of_scaled hp νβ μZ hνβ_Ioo hμ hμZ0 hlim hbdd y)

/-- **Theorem 1 for Neuts' chain `(Y_n)` (`t * μZ(ln Z > t) → 0` form)** (`main.tex:83-90`). -/
theorem thm1_neutsKernel_isRecurrent_of_tendsto_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0)
    (hc : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 0)) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsRecurrent y :=
  thm1_neutsKernel_isRecurrent_of_scaled hp νβ μZ hνβ_Ioo hμ hμZ0
    (hc.limsup_eq.symm ▸ mul_pos (div_pos (sub_pos.mpr hp.2) hp.1) hμ.2.2) hc.isBoundedUnder_le

/-- **Theorem 2 for Neuts' chain `(Y_n)` (compound-tail form)** (`main.tex:96-102`, `144-151`). -/
theorem thm2_neutsKernel_isTransient_of_compoundTail {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ_pos : 0 < μZ {k : ℕ | 1 ≤ k})
    (hH2 : ∃ θ : ℝ, 0 < θ ∧ Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) νβ)
    (hlim : (μ : EReal) < liminf (fun t : ℝ ↦ ((t * (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ).real
        {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsTransient y := fun y ↦
  (isTransient_neutsKernel_iff_catastropheKernel_state hp νβ μZ (hνβ_Ioo ▸ zero_lt_one) hμZ_pos
    y y).mpr (thm2_embeddedX_isTransient_of_compoundTail hp νβ μZ hνβ_Ioo hμ hμZ_pos hH2 hlim y)

/-- **Theorem 2 for Neuts' chain `(Y_n)` (scaled form)** (`main.tex:96-102`, `144-151`). -/
theorem thm2_neutsKernel_isTransient_of_scaled {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0)
    (hH2 : ∃ θ : ℝ, 0 < θ ∧ Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) νβ)
    (hlim : (((1 - p) / p) * μ : EReal) <
      liminf (fun t : ℝ ↦ ((t * μZ.real {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsTransient y := fun y ↦
  (isTransient_neutsKernel_iff_catastropheKernel_state hp νβ μZ (hνβ_Ioo ▸ zero_lt_one)
    (pos_Ici_of_zero_eq_zero' hμZ0) y y).mpr
    (thm2_embeddedX_isTransient_of_scaled hp νβ μZ hνβ_Ioo hμ hμZ0 hH2 hlim y)

/-- **Theorem 2 for Neuts' chain `(Y_n)` (`t * μZ(ln Z > t) → +∞` form)** (`main.tex:96-102`). -/
theorem thm2_neutsKernel_isTransient_of_tendsto_atTop {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0)
    (hH2 : ∃ θ : ℝ, 0 < θ ∧ Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) νβ)
    (hinf : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop atTop) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsTransient y :=
  thm2_neutsKernel_isTransient_of_compoundTail hp νβ μZ hνβ_Ioo hμ (pos_Ici_of_zero_eq_zero' hμZ0)
    hH2 ((EReal.tendsto_coe_atTop.comp (tendsto_logTail_compoundGeomMeasure_atTop hp μZ hμZ0
      hinf)).liminf_eq.symm ▸ EReal.coe_lt_top μ)

/-- **Theorem 3 for Neuts' chain `(Y_n)`** (`main.tex:107-109`, `144-151`, `612-615`). -/
theorem thm3_neutsKernel_isPositiveRecurrent_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsPositiveRecurrent y ↔ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ :=
  fun y ↦ (isPositiveRecurrent_neutsKernel_iff_catastropheKernel_state hp νβ μZ
    (hνβ_Ioo ▸ zero_lt_one) (pos_Ici_of_zero_eq_zero' hμZ0) y y).trans
    (thm3_embeddedX_isPositiveRecurrent_iff hp νβ μZ hνβ_Ioo hμ hμZ0 y)

/-- Null recurrence dichotomy for Neuts' chain `(Y_n)` (`main.tex:107-109`, `144-151`). -/
theorem neutsKernel_isNullRecurrent_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0) :
    ∀ y : ℕ, (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
      (νβ.prod μZ)).IsNullRecurrent y ↔
      (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
        (νβ.prod μZ)).IsRecurrent y ∧ ¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ :=
  fun y ↦ by rw [Kernel.isNullRecurrent_iff_isRecurrent_and_not_isPositiveRecurrent,
    thm3_neutsKernel_isPositiveRecurrent_iff hp νβ μZ hνβ_Ioo hμ hμZ0 y]

/-! ### Part 3: Section 3 `pCat`-parameterized aliases (`main.tex:144-150`) -/

/-- **Theorem 1 for Neuts' chain `(Y_n)` (`pCat` parameterization)** (`main.tex:144-150`). -/
theorem thm1_neutsKernel_pCat_isRecurrent {pCat : unitInterval} (hpCat : (pCat : ℝ) ∈ Set.Ioo 0 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0)
    (hlim : limsup (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop <
      ((pCat : ℝ) / (1 - (pCat : ℝ))) * μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) := by isBoundedDefault) :
    ∀ y : ℕ, (neutsKernel pCat (νβ.prod μZ)).IsRecurrent y := by
  have hp : 1 - (pCat : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hpCat.2, sub_lt_self 1 hpCat.1⟩
  simpa only [show (⟨1 - (1 - (pCat : ℝ)), sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ :
    unitInterval) = pCat from Subtype.ext (by ring)] using
    thm1_neutsKernel_isRecurrent_of_scaled hp νβ μZ hνβ_Ioo hμ hμZ0
      (by simpa only [sub_sub_cancel] using hlim) hbdd

/-- **Theorem 2 for Neuts' chain `(Y_n)` (`pCat` parameterization)** (`main.tex:144-150`). -/
theorem thm2_neutsKernel_pCat_isTransient {pCat : unitInterval} (hpCat : (pCat : ℝ) ∈ Set.Ioo 0 1)
    (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] (μZ : Measure ℕ)
    [IsProbabilityMeasure μZ] (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0)
    (hH2 : ∃ θ : ℝ, 0 < θ ∧ Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) νβ)
    (hlim : ((((pCat : ℝ) / (1 - (pCat : ℝ))) * μ : ℝ) : EReal) <
      liminf (fun t : ℝ ↦ ((t * μZ.real {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop) :
    ∀ y : ℕ, (neutsKernel pCat (νβ.prod μZ)).IsTransient y := by
  have hp : 1 - (pCat : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hpCat.2, sub_lt_self 1 hpCat.1⟩
  simpa only [show (⟨1 - (1 - (pCat : ℝ)), sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ :
    unitInterval) = pCat from Subtype.ext (by ring)] using
    thm2_neutsKernel_isTransient_of_scaled hp νβ μZ hνβ_Ioo hμ hμZ0 hH2
      (by simp only [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul,
        sub_sub_cancel]; exact hlim)

/-- **Theorem 3 for Neuts' chain `(Y_n)` (`pCat` parameterization)** (`main.tex:144-150`). -/
theorem thm3_neutsKernel_pCat_isPositiveRecurrent_iff {pCat : unitInterval}
    (hpCat : (pCat : ℝ) ∈ Set.Ioo 0 1) (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0) :
    ∀ y : ℕ, (neutsKernel pCat (νβ.prod μZ)).IsPositiveRecurrent y ↔
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
  have hp : 1 - (pCat : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hpCat.2, sub_lt_self 1 hpCat.1⟩
  simpa only [show (⟨1 - (1 - (pCat : ℝ)), sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ :
    unitInterval) = pCat from Subtype.ext (by ring)] using
    thm3_neutsKernel_isPositiveRecurrent_iff hp νβ μZ hνβ_Ioo hμ hμZ0

/-- Null recurrence dichotomy for `(Y_n)` (`pCat` parameterization) (`main.tex:144-150`). -/
theorem neutsKernel_pCat_isNullRecurrent_iff {pCat : unitInterval}
    (hpCat : (pCat : ℝ) ∈ Set.Ioo 0 1) (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ]
    (hνβ_Ioo : νβ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} = 1)
    {μ : ℝ} (hμ : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) νβ ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂νβ ∧ 0 < μ) (hμZ0 : μZ {0} = 0) :
    ∀ y : ℕ, (neutsKernel pCat (νβ.prod μZ)).IsNullRecurrent y ↔
      (neutsKernel pCat (νβ.prod μZ)).IsRecurrent y ∧
        ¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
  have hp : 1 - (pCat : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hpCat.2, sub_lt_self 1 hpCat.1⟩
  simpa only [show (⟨1 - (1 - (pCat : ℝ)), sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ :
    unitInterval) = pCat from Subtype.ext (by ring)] using
    neutsKernel_isNullRecurrent_iff hp νβ μZ hνβ_Ioo hμ hμZ0

/-! ### Part 4: Sample-path coupling bridge (`main.tex:588-615`) -/

/-- Full sample-path coupling bridge (`main.tex:588-615`): under Section 5 hypotheses with
`Z 0 = 0`, `(Y_n)` and `(X'_n)` follow their Markov chain laws, `neutsCompoundZ` are i.i.d.
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ`, and all four Markov-chain
properties agree at every `(y, z)`. -/
theorem hasLaw_neutsProcessY_and_embeddedX_of_init_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G Z : ℕ → Ω → ℕ} {β : ℕ → Ω → unitInterval} {ξ : ℕ → ℕ → Ω → ℕ}
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (νβ : Measure unitInterval) [IsProbabilityMeasure νβ]
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hνβ : 0 < νβ {b | (b : ℝ) ∈ Set.Ioo 0 1})
    (hμZ : 0 < μZ {k : ℕ | 1 ≤ k}) (hG_meas : ∀ i : ℕ, Measurable (G i))
    (hG_pos : ∀ i ≥ 1, ∀ ω : Ω, 1 ≤ G i ω) (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) P)
    (hZ_meas : ∀ i : ℕ, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P) (hZ0 : ∀ ω : Ω, Z 0 ω = 0)
    (hβ_meas : ∀ t : ℕ, Measurable (β t)) (hW_meas : ∀ t j : ℕ, Measurable (ξ t j))
    (hW_indep : iIndepFun (fun t ω ↦ (β t ω, fun j ↦ ξ t j ω)) P)
    (hW_law : ∀ t : ℕ, HasLaw (fun ω ↦ (β t ω, fun j ↦ ξ t j ω)) (berSeqLaw νβ) P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    (hW_indep_GZ : IndepFun (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
      (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P) :
    HasLaw (fun ω n ↦ neutsProcessY G Z ξ n ω) (markovChainLaw (Measure.dirac 0)
      (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩ (νβ.prod μZ))) P ∧
      HasLaw (fun ω n ↦ neutsEmbeddedX G Z ξ n ω) (markovChainLaw (Measure.dirac 0)
        (catastropheKernel (νβ.prod (compoundRandomSumMeasure (geometricMeasure
          ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ)))) P ∧
      (∀ n ≥ 1, HasLaw (neutsCompoundZ G Z n) (compoundRandomSumMeasure (geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩) μZ) P) ∧
      iIndepFun (fun n ω ↦ neutsCompoundZ G Z (n + 1) ω) P ∧
      (∀ y z : ℕ, ((neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
          (νβ.prod μZ)).IsRecurrent y ↔ (catastropheKernel (νβ.prod (compoundRandomSumMeasure
            (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩)
            μZ))).IsRecurrent z) ∧
        ((neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
            (νβ.prod μZ)).IsTransient y ↔ (catastropheKernel (νβ.prod (compoundRandomSumMeasure
              (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩)
              μZ))).IsTransient z) ∧
        ((neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
            (νβ.prod μZ)).IsPositiveRecurrent y ↔ (catastropheKernel (νβ.prod
              (compoundRandomSumMeasure (geometricMeasure
                ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩)
                μZ))).IsPositiveRecurrent z) ∧
        ((neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
            (νβ.prod μZ)).IsNullRecurrent y ↔ (catastropheKernel (νβ.prod
              (compoundRandomSumMeasure (geometricMeasure
                ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩)
                μZ))).IsNullRecurrent z)) := by
  have hP : IsProbabilityMeasure P := ⟨by
    have hu : (P.map (Z 1)) Set.univ = 1 := by rw [(hZ_law 1 le_rfl).map_eq, measure_univ]
    rwa [Measure.map_apply (hZ_meas 1) MeasurableSet.univ, Set.preimage_univ] at hu⟩
  have hZ0_eq : Z 0 = fun _ ↦ 0 := funext hZ0
  have hmap_Z0 : P.map (Z 0) = Measure.dirac 0 := by
    rw [hZ0_eq, Measure.map_const, measure_univ, one_smul]
  have hW_indep_all : IndepFun (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
      (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P := by
    rw [show (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) =
      (Prod.mk (0 : ℕ)) ∘ (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) from
      funext fun ω ↦ by simp [hZ0 ω]]
    exact hW_indep_GZ.comp (measurable_const.prodMk measurable_id) measurable_id
  refine ⟨?_, hasLaw_neutsEmbeddedX_of_init_zero hp.1.le hp.2 νβ μZ hG_meas hG_pos hG_indep
      hG_law hZ_meas hZ_indep hZ_law hZ0 hβ_meas hW_meas hW_indep hW_law hGZ_indep hW_indep_GZ,
    fun _ hn ↦ hasLaw_neutsCompoundZ hp.1.le hp.2 hG_meas hG_pos hG_indep hG_law hZ_meas hZ_indep
      hZ_law hGZ_indep hn, iIndepFun_neutsCompoundZ hp.1.le hp.2 hG_meas hG_pos hG_indep hG_law
      hZ_meas hZ_indep hZ_law hGZ_indep, fun y z ↦
    ⟨isRecurrent_neutsKernel_iff_catastropheKernel_state hp νβ μZ hνβ hμZ y z,
      isTransient_neutsKernel_iff_catastropheKernel_state hp νβ μZ hνβ hμZ y z,
      isPositiveRecurrent_neutsKernel_iff_catastropheKernel_state hp νβ μZ hνβ hμZ y z,
      isNullRecurrent_neutsKernel_iff_catastropheKernel_state hp νβ μZ hνβ hμZ y z⟩⟩
  rw [← hmap_Z0]
  exact hasLaw_neutsProcessY hp.1.le hp.2 νβ μZ hG_meas hG_pos hG_indep hG_law hZ_meas hZ_indep
    hZ_law hβ_meas hW_meas hW_indep hW_law hGZ_indep (by rw [hZ0_eq]; exact indepFun_const_left 0 _)
    hW_indep_all

/-! ### Part 5: Section 5 mean-cluster-size Markov-chain separation theorem (`main.tex:612-615`) -/

private lemma not_integrable_log_of_tendsto_logTail_pos {μZ : Measure ℕ} [IsProbabilityMeasure μZ]
    {c : ℝ} (hc : 0 < c)
    (hc_lim : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 c)) :
    ¬ Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μZ := by
  intro hInt; let mN : MeasureSpace ℕ := ⟨μZ⟩
  let a : ℕ → ℝ := fun j ↦ μZ.real {k : ℕ | (j : ℝ) < Real.log (k : ℝ)}
  have ha_sum : Summable a := by
    have hlt : (∑' j : ℕ, μZ {k : ℕ | (j : ℝ) < Real.log (k : ℝ)}) < ⊤ :=
      ProbabilityTheory.tsum_prob_mem_Ioi_lt_top (Ω := ℕ) hInt Real.log_natCast_nonneg
    simpa only [Measure.real_def, a] using ENNReal.summable_toReal hlt.ne
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hIco_zero : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ico n (2 * n), a j) atTop (𝓝 0) := by
    have h1 := ha_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using ((h1.comp h2n).sub h1).congr fun n ↦
      (Finset.sum_Ico_eq_sub a (by omega : n ≤ 2 * n)).symm
  have hlow : ∀ n : ℕ, (n : ℝ) * a (2 * n) ≤ ∑ j ∈ Finset.Ico n (2 * n), a j := fun n ↦
    calc (n : ℝ) * a (2 * n) = ∑ _j ∈ Finset.Ico n (2 * n), a (2 * n) := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico n (2 * n), a j := Finset.sum_le_sum fun j hj ↦
          measureReal_mono (fun k (hk : (2 * n : ℕ) < Real.log (k : ℝ)) ↦
            lt_of_le_of_lt (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le) hk) (measure_ne_top μZ _)
  have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) * a (2 * n)) atTop (𝓝 (c / 2)) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) * a (2 * n)) =
      fun n ↦ (((2 * n : ℕ) : ℝ) * a (2 * n)) / 2 from funext fun n ↦ by push_cast; ring]
    exact (hc_lim.comp (tendsto_natCast_atTop_atTop.comp h2n)).div_const 2
  linarith [le_of_tendsto_of_tendsto hhalf hIco_zero (Eventually.of_forall hlow)]

/-- **Section 5 Markov-chain separation theorem** (`main.tex:612-615`): for `p ∈ (0, 1)`
with `p ≠ 1 / 2`, `μZ {0} = 0`, and `t * μZ(ln Z > t) → c > 0`, there exists `β ∈ (0, 1)`
separating `catastropheKernel ((Measure.dirac β).prod μZ)` from both
`catastropheKernel ((Measure.dirac β).prod (compoundRandomSumMeasure (geometricMeasure`
`⟨1 - p, ...⟩) μZ))` and `neutsKernel ⟨1 - p, ...⟩ ((Measure.dirac β).prod μZ)`. -/
theorem exists_beta_separating_neuts_and_catastrophe {p c : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hp_ne : p ≠ 1 / 2) (hc : 0 < c) (μZ : Measure ℕ) [IsProbabilityMeasure μZ]
    (hμZ0 : μZ {0} = 0)
    (hc_lim : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 c)) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 0 < μZ {k₀} ∧ ∃ β : unitInterval, (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / 2 < p →
        (∀ x ≥ k₀, (catastropheKernel ((Measure.dirac β).prod μZ)).IsNullRecurrent x) ∧
        (∀ y : ℕ, (catastropheKernel ((Measure.dirac β).prod (compoundRandomSumMeasure
            (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩)
            μZ))).IsTransient y ∧
          (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
            ((Measure.dirac β).prod μZ)).IsTransient y)) ∧
      (p < 1 / 2 →
        (∀ x ≥ k₀, (catastropheKernel ((Measure.dirac β).prod μZ)).IsTransient x) ∧
        (∀ y : ℕ, (catastropheKernel ((Measure.dirac β).prod (compoundRandomSumMeasure
            (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩)
            μZ))).IsNullRecurrent y ∧
          (neutsKernel ⟨1 - p, sub_nonneg.mpr hp.2.le, sub_le_self 1 hp.1.le⟩
            ((Measure.dirac β).prod μZ)).IsNullRecurrent y)) := by
  obtain ⟨k₀, hk₀, hμZ_k₀⟩ := exists_pos_singleton_of_pos_Ici (pos_Ici_of_zero_eq_zero' hμZ0)
  obtain ⟨_, μ, hμ_pos, hsep⟩ := exists_mu_separating_compound_scaling hp.1 hp.2 hp_ne hc
  let β : unitInterval :=
    ⟨Real.exp (-μ), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hβ : (β : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-μ), Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hβ_log : -Real.log (β : ℝ) = μ := by simp [β]
  have hνβ_Ioo : (Measure.dirac β) {b : unitInterval | (b : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = 1 := by
    have hm : MeasurableSet {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} :=
      measurableSet_Ioo.preimage measurable_subtype_coe
    rw [Measure.dirac_apply' β hm,
      Set.indicator_of_mem (show β ∈ {b : unitInterval | (b : ℝ) ∈ Set.Ioo 0 1} from hβ),
      Pi.one_apply]
  have hμ_dirac : Integrable (fun b : unitInterval ↦ -Real.log (b : ℝ)) (Measure.dirac β) ∧
      μ = ∫ b : unitInterval, -Real.log (b : ℝ) ∂(Measure.dirac β) ∧ 0 < μ :=
    ⟨integrable_dirac (by simp), by rw [integral_dirac, hβ_log], hμ_pos⟩
  have hH2_dirac : ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun b : unitInterval ↦ (b : ℝ) ^ (-θ)) (Measure.dirac β) :=
    ⟨1, zero_lt_one, integrable_dirac (by simp)⟩
  have hnot_int := not_integrable_log_of_tendsto_logTail_pos hc hc_lim
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ μZ)
  let q₀ : ℕ → (ℕ → ℕ) → unitInterval × ℕ := fun i ω ↦ (β, ω i)
  have hq₀_m : ∀ i : ℕ, Measurable (q₀ i) := fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hq₀_ind : iIndepFun q₀ P₀ :=
    (iIndepFun_infinitePi (X := fun _ (k : ℕ) ↦ k) (fun _ ↦ measurable_id)).comp
      (fun _ k ↦ (β, k)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hq₀_law : ∀ i : ℕ, P₀.map (q₀ i) = (Measure.dirac β).prod μZ := fun i ↦ by
    have hm : Measurable (Prod.mk β : ℕ → unitInterval × ℕ) := measurable_prodMk_left
    rw [show q₀ i = Prod.mk β ∘ (· i) from rfl, ← Measure.map_map hm (measurable_pi_apply i),
      Measure.infinitePi_map_eval, ← Measure.dirac_prod]
  have hν₀ : 0 < ((Measure.dirac β).prod μZ)
      {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = k₀} := by
    refine lt_of_lt_of_le ?_ (measure_mono (show ({β} : Set unitInterval) ×ˢ ({k₀} : Set ℕ) ⊆ _
      from fun _ h ↦ ⟨h.1 ▸ hβ, h.2⟩))
    rw [Measure.prod_prod, Measure.dirac_apply' β (measurableSet_singleton β)]
    simpa [Set.indicator_of_mem] using hμZ_k₀
  have hμ₀ : HasFiniteLogEnvironmentMoment P₀ (fun ω ↦ ((q₀ 1 ω).1 : ℝ)) μ :=
    (hasFiniteLogEnvironmentMoment_iff _ _ _).mpr ⟨by dsimp only [q₀]; exact integrable_const _,
      by dsimp only [q₀]; simp [integral_const, hβ_log], hμ_pos⟩
  have hlog₀ : ∀ t : ℝ, logTailProb P₀ (fun ω ↦ (q₀ 1 ω).2) t =
      μZ.real {k : ℕ | t < Real.log (k : ℝ)} := fun t ↦ by
    dsimp only [q₀]; rw [logTailProb_apply, Measure.real_def, Measure.real_def,
      ← Measure.infinitePi_map_eval (fun _ : ℕ ↦ μZ) 1,
      Measure.map_apply (measurable_pi_apply 1) MeasurableSet.of_discrete]; rfl
  refine ⟨k₀, hk₀, hμZ_k₀, β, hβ, fun hp_gt ↦ ?_, fun hp_lt ↦ ?_⟩
  · have hscaled : c < μ ∧ μ < (p / (1 - p)) * c := hsep.elim id fun h ↦ by
      have : c < (p / (1 - p)) * c := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr hp.2)]; nlinarith
      linarith [h.1.trans h.2]
    have hH1 : Hypothesis1 P₀ (fun i ω ↦ ((q₀ i ω).1 : ℝ)) (fun i ω ↦ (q₀ i ω).2) :=
      (hypothesis1_iff P₀ _ _).mpr (by dsimp only [q₀]; exact indepFun_const_left _ _)
    have hrec : ∀ x ≥ k₀, (catastropheKernel ((Measure.dirac β).prod μZ)).IsRecurrent x :=
      fun x hx ↦ thm1_isRecurrent hk₀ hν₀ hq₀_m hq₀_ind hq₀_law hH1
        (fun _ ↦ Eventually.of_forall fun _ ↦ hβ) hμ₀
        (by simpa only [hlog₀] using hc_lim.limsup_eq.symm ▸ hscaled.1)
        (by simpa only [hlog₀] using hc_lim.isBoundedUnder_le) hx
    have hlaw_prod : ∀ i : ℕ, P₀.map (fun ω ↦ ((β : ℝ), ω (i + 1))) =
        ((Measure.dirac β).prod μZ).map (Prod.map Subtype.val id) := fun i ↦ by
      have hm1 : Measurable (Prod.mk (β : ℝ) : ℕ → ℝ × ℕ) := measurable_prodMk_left
      have hm2 : Measurable (Prod.mk β : ℕ → unitInterval × ℕ) := measurable_prodMk_left
      rw [show (fun ω : ℕ → ℕ ↦ ((β : ℝ), ω (i + 1))) = Prod.mk (β : ℝ) ∘ (· (i + 1)) from rfl,
        ← Measure.map_map hm1 (measurable_pi_apply (i + 1)), Measure.infinitePi_map_eval,
        Measure.dirac_prod, Measure.map_map (measurable_subtype_coe.prodMap measurable_id) hm2]; rfl
    have hnot_in : ¬ HasFiniteLogInfluxMoment P₀ (fun ω ↦ ω 1) := by
      have hiff := integrable_map_measure (μ := P₀) (Measurable.of_discrete
        (f := fun k : ℕ ↦ Real.log (k : ℝ))).aestronglyMeasurable
        (measurable_pi_apply 1).aemeasurable
      rw [Measure.infinitePi_map_eval, hasFiniteLogInfluxMoment_iff] at *
      exact fun h ↦ hnot_int (hiff.mpr h)
    have hlim_inf : (((1 - p) / p) * μ : EReal) <
        liminf (fun t : ℝ ↦ ((t * μZ.real {k : ℕ | t < Real.log (k : ℝ)} : ℝ) : EReal)) atTop := by
      have hlt : ((1 - p) / p) * μ < c := lt_of_lt_of_eq
        (mul_lt_mul_of_pos_left hscaled.2 (div_pos (sub_pos.mpr hp.2) hp.1))
        (by field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne'])
      rw [(EReal.tendsto_coe.mpr hc_lim).liminf_eq]
      simpa only [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul] using
        EReal.coe_lt_coe_iff.mpr hlt
    exact ⟨fun x hx ↦ (isNullRecurrent_catastropheKernel_iff hk₀ hν₀ (β := fun _ _ ↦ (β : ℝ))
        (Z := fun i ω ↦ ω i) (fun _ ↦ measurable_const) (fun i ↦ measurable_pi_apply (i + 1))
        (fun _ _ ↦ hβ) (((iIndepFun_infinitePi (X := fun _ (k : ℕ) ↦ k)
          (fun _ ↦ measurable_id)).precomp Nat.succ_injective).comp (fun _ k ↦ ((β : ℝ), k))
          (fun _ ↦ measurable_prodMk_left)) hlaw_prod hμ₀ hx).mpr ⟨hrec x hx, hnot_in⟩,
      fun y ↦ ⟨thm2_embeddedX_isTransient_of_scaled hp _ μZ hνβ_Ioo hμ_dirac hμZ0 hH2_dirac
        hlim_inf y, thm2_neutsKernel_isTransient_of_scaled hp _ μZ hνβ_Ioo hμ_dirac hμZ0 hH2_dirac
        hlim_inf y⟩⟩
  · have hscaled : (p / (1 - p)) * c < μ ∧ μ < c := hsep.elim (fun h ↦ by
      have : (p / (1 - p)) * c < c := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hp.2)]; nlinarith
      linarith [h.1.trans h.2]) id
    have hlim_sup : limsup (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop <
        ((1 - p) / p) * μ := by
      rw [hc_lim.limsup_eq]
      exact lt_of_eq_of_lt (by field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne'])
        (mul_lt_mul_of_pos_left hscaled.1 (div_pos (sub_pos.mpr hp.2) hp.1))
    refine ⟨fun x hx ↦ thm2_isTransient hk₀ hν₀ hq₀_m hq₀_ind hq₀_law
      (fun _ ↦ Eventually.of_forall fun _ ↦ hβ) hμ₀
      ((hypothesis2_iff P₀ _).mpr ⟨1, zero_lt_one, by dsimp only [q₀]; exact integrable_const _⟩)
      (by simpa only [hlog₀, (EReal.tendsto_coe.mpr hc_lim).liminf_eq, EReal.coe_lt_coe_iff]
        using hscaled.2) hx, fun y ↦ ⟨?_, ?_⟩⟩
    · rw [embeddedX_isNullRecurrent_iff hp _ μZ hνβ_Ioo hμ_dirac hμZ0 y]
      exact ⟨thm1_embeddedX_isRecurrent_of_scaled hp _ μZ hνβ_Ioo hμ_dirac hμZ0 hlim_sup
        hc_lim.isBoundedUnder_le y, hnot_int⟩
    · rw [neutsKernel_isNullRecurrent_iff hp _ μZ hνβ_Ioo hμ_dirac hμZ0 y]
      exact ⟨thm1_neutsKernel_isRecurrent_of_scaled hp _ μZ hνβ_Ioo hμ_dirac hμZ0 hlim_sup
        hc_lim.isBoundedUnder_le y, hnot_int⟩

end Papers.arxiv_2211_14193
